/* Starfall Accord – tactical combat simulation (v1)
   Pure simulation: no DOM, no rendering. Runs in the browser (window.SFCE) and in Node (module.exports).
   Units: kilometres, seconds, degrees in data / radians inside. +Z forward, +Y up, +X port (ship local).
   Deterministic for a given seed. Rendering reads battle.ships / battle.proj / battle.ev and never changes results. */
(function (root) {
  'use strict';
  const ROUND = 10;            // seconds per BotF-style combat round: a ship's game attack is its damage per round
  const SECT = ['forward', 'aft', 'port', 'starboard', 'dorsal', 'ventral'];
  const ARENA = 45;            // km from the battle centre beyond which a retreating ship has escaped
  const ORDERS = ['charge', 'assault', 'circle', 'strafe', 'evade', 'flank', 'pursue', 'standoff', 'focus_fire', 'escort', 'screen', 'hold_position', 'ambush', 'board', 'ram', 'retreat', 'repair', 'surrender', 'hail'];
  const FORMS = ['wedge', 'line', 'column', 'sphere', 'echelon', 'screen', 'flagship_escort'];
  const TRAIT_ATK = { atk: 1.10, spy: 1.15 };   // existing game faction multipliers (attack)
  const NEVER_RETREAT = { atk: true };          // Ashdarians seek a glorious death: they never retreat or surrender on their own
  const LUCK_SIDE = .07, LUCK_SHIP = .03, LUCK_CAP = .15;   // fortune of battle: per-side and per-ship performance rolls

  /* ---------- vectors ---------- */
  const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]], sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const mul = (a, s) => [a[0] * s, a[1] * s, a[2] * s], dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const len = a => Math.sqrt(dot(a, a)), norm = a => { const l = len(a); return l > 1e-9 ? mul(a, 1 / l) : [0, 0, 1]; };
  const dist = (a, b) => len(sub(a, b)), clamp = (x, a, b) => x < a ? a : x > b ? b : x;
  // ship basis: f forward, u up, l = u x f (port / +X)
  const toWorld = (s, p) => add(s.pos, add(add(mul(s.l, p[0]), mul(s.u, p[1])), mul(s.f, p[2])));
  const toLocalDir = (s, d) => [dot(d, s.l), dot(d, s.u), dot(d, s.f)];
  function rotateTowards(v, t, maxAng) {           // rotate unit v towards unit t by at most maxAng
    const c = clamp(dot(v, t), -1, 1), ang = Math.acos(c);
    if (ang <= maxAng || ang < 1e-6) return t.slice();
    let ax = cross(v, t); if (len(ax) < 1e-6) ax = Math.abs(v[1]) < .9 ? [0, 1, 0] : [1, 0, 0];
    ax = norm(ax); const k = maxAng, ck = Math.cos(k), sk = Math.sin(k);
    return norm(add(add(mul(v, ck), mul(cross(ax, v), sk)), mul(ax, dot(ax, v) * (1 - ck))));
  }
  function gauss(r) { const u = Math.max(1e-9, r()), v = r(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v); }
  function rng(seed) { let a = seed >>> 0; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }

  /* ---------- setup ---------- */
  function formationSlots(form, n, spacing) {
    const S = [];
    for (let i = 0; i < n; i++) {
      const k = i - (n - 1) / 2, r = Math.ceil(i / 2) * (i % 2 ? 1 : -1);
      switch (form) {
        case 'column': S.push([0, 0, -i * spacing]); break;
        case 'wedge': S.push([r * spacing, 0, -Math.abs(r) * spacing * .8]); break;
        case 'echelon': S.push([i * spacing, 0, -i * spacing * .7]); break;
        case 'sphere': { const g = i * 2.39996, y = n > 1 ? 1 - 2 * i / (n - 1) : 0, rr = Math.sqrt(1 - y * y); S.push([Math.cos(g) * rr * spacing * 1.4, y * spacing * 1.2, Math.sin(g) * rr * spacing * 1.4]); break; }
        case 'screen': S.push([k * spacing * 1.4, (i % 2 ? .4 : -.4) * spacing, spacing * (i % 2 ? .6 : 0)]); break;
        case 'flagship_escort': S.push(i === 0 ? [0, 0, 0] : [Math.cos(i * 1.7) * spacing, Math.sin(i * 1.3) * .5 * spacing, Math.sin(i * 1.7) * spacing]); break;
        default: S.push([k * spacing, 0, 0]);   // line abreast
      }
    }
    return S;
  }
  function shipStats(D, gt, fac, research, rigId, strength) {
    let base = D.ships[gt];
    if (strength) base = { atk: Math.round(strength * ((D.stationRules && D.stationRules.attackRatio) || .4)), hp: strength, spd: 0, rng: 0 };   // world defence split across its orbital batteries
    if (!base && D.stations[gt] != null) base = { atk: Math.round(D.stations[gt] * ((D.stationRules && D.stationRules.attackRatio) || .4)), hp: D.stations[gt], spd: 0, rng: 0 };   // game base strength 30/51/80/136, attack ratio provisional
    if (!base && D.proposals[rigId]) base = D.proposals[rigId];
    if (!base) base = { atk: 5, hp: 10, spd: 0, rng: 0 };
    const w = (research && research.weap) || 1, c = (research && research.cons) || 1;
    return { atk: base.atk * (1 + .2 * (w - 1)) * (TRAIT_ATK[fac] || 1), hp: base.hp * (1 + .2 * (c - 1)), spd: base.spd };
  }
  function sizeClassOf(D, gt) { const m = D.balance.mobility.types[gt]; return m ? m.sizeClass : 'station'; }

  function makeShip(D, b, spec, side, idx, pos, fwd) {
    const rig = D.rigs[spec.shipId], gt = spec.gameType, fac = side.faction;
    const st = spec.atk != null ? { atk: spec.atk, hp: spec.hp, spd: 0 } : shipStats(D, gt, fac, b.research, spec.shipId, spec.strength);
    const mob = D.balance.mobility.types[gt] || { maxSpeedKmS: 0, accelKmS2: 0, turnDegS: 0, pitchDegS: 0, rollDegS: 0, massKt: 2000, sizeClass: 'station' };
    const def = D.balance.defence.types[gt] || { shieldShareOfHull: .5, shieldRechargePerSec: .01, armourShareOfHull: .3, armourReduction: .2 };
    const crew = D.balance.crew.ranks[spec.crew || 'regular'] || D.balance.crew.ranks.regular;
    const fprof = D.balance.factions.factions[fac] || D.balance.factions.factions.minor || {};
    const H = st.hp, hull0 = clamp(spec.hull == null ? 1 : spec.hull, .05, 1);
    const shieldMult = 1 + (fprof.shieldPowerBonus || 0);
    const S = H * def.shieldShareOfHull * shieldMult, Ar = H * def.armourShareOfHull * (1 - def.armourReduction), Str = H - H * def.shieldShareOfHull - H * def.armourShareOfHull;   // armour stores (1-r) of its share and takes (1-r) of incoming damage, so it soaks exactly its share of hull
    const dist6 = rig ? rig.dist : [1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6];
    const dmax = Math.max(...dist6), scap = dist6.map(d => S * d / dmax);   // strongest sector holds the full shield share, so one direction costs shield + armour + structure = hull
    const u = [0, 1, 0], f = norm(fwd), l = norm(cross(u, f));
    const s = {
      src: spec, id: side.id + ':' + idx, sideId: side.id, side, idx, gt, rigId: spec.shipId, rig, fac, name: rig ? rig.d : gt === 'battery' ? 'Orbital battery' : gt,
      pos: pos.slice(), vel: [0, 0, 0], f, u: cross(f, l), l, bank: 0,
      radius: rig ? Math.max(rig.dim[0], rig.dim[2]) * .5 : .2, sizeClass: mob.sizeClass || sizeClassOf(D, gt),
      armRed: def.armourReduction || 0, isStation: !mob.maxSpeedKmS, atk: st.atk, H, maxShield: scap.slice(), shield: scap.map(x => x * hull0), rech: def.shieldRechargePerSec, armourMax: Ar, armour: Ar * hull0, structMax: Str, struct: Str * hull0,
      mob, crew, crewKey: spec.crew || 'regular', power: spec.power || 'balanced', fprof,
      sub: { propulsion: 1, thrusters: 1, shields: 1, reactor: 1, sensors: 1, command: 1, damage_control: 1 }, zoneHp: {},
      hps: [], order: 'hold_position', target: null, tspec: 'nearest', state: {}, alive: true, status: 'active',
      lastHit: -99, cloaked: false, canCloak: !!((D.ships[gt] || {}).cloak), cloakAt: 0, ambushUntil: 0, firedUpon: false, dmgDealt: 0, dmgTaken: 0, shots: 0, hits: 0, kills: 0, firstHitSector: null, mass: mob.massKt || 100
    };
    if (rig) {
      rig.hp.forEach((h, k) => {
        const bat = rig.bats[h[0]], w = D.weapons[bat[0]];
        const nInBat = rig.hp.filter(x => x[0] === h[0]).length;
        s.hps.push({ k, bat: h[0], w, wid: bat[0], cat: bat[2], pos: h[1], f: h[2], r: h[3], u: h[4], yaw: [h[5] * Math.PI / 180, h[6] * Math.PI / 180], pitch: [h[7] * Math.PI / 180, h[8] * Math.PI / 180], track: h[9] || 30, zone: h[10], dps: st.atk * bat[1] / nInBat / ROUND, cd: 0, tgt: null, inArcTime: 0, totalTime: 0 });
        if (h[10]) s.zoneHp[h[10]] = 1;
      });
    } else {
      s.hps.push({ k: 0, bat: 0, w: D.weapons.phase_beam, wid: 'phase_beam', cat: 'energy_beam', pos: [0, 0, 0], f: [0, 0, 1], r: [-1, 0, 0], u: [0, 1, 0], yaw: [-Math.PI, Math.PI], pitch: [-1.5, 1.5], track: 60, zone: '', dps: st.atk / ROUND, cd: 0, tgt: null, inArcTime: 0, totalTime: 0 });
    }
    { let fw = 0, tot = 0; for (const h of s.hps) { if (h.cat === 'point_defence') continue; tot += h.dps; const fwd = dot(h.f, [0, 0, 1]) > .5 && h.yaw[0] <= .1 && h.yaw[1] >= -.1; if (fwd) fw += h.dps; } s.fwdShare = tot ? fw / tot : .5;
      let ah = Math.PI; for (const h of s.hps) if (h.cat !== 'point_defence' && dot(h.f, [0, 0, 1]) > .5) ah = Math.min(ah, Math.min(-h.yaw[0], h.yaw[1])); s.arcHalf = Math.max(.1, ah); }
    return s;
  }

  function tierOf(w, research) {
    let t = w.tiers[0];
    for (const x of w.tiers) { const k = Object.keys(x.requires)[0]; if (((research && research[k]) || 1) >= x.requires[k]) t = x; }
    return t;
  }

  function create(scn, D, opt = {}) {
    D = D || root.SFC;
    const seed = opt.seed == null ? 1 : opt.seed;
    const env = D.balance.environments.environments[scn.environment] || D.balance.environments.environments.deep_space;
    const b = { t: 0, D, scn, env, envId: scn.environment || 'deep_space', research: scn.researchLevels || {}, rnd: rng(seed), seed, ships: [], proj: [], obstacles: [], ev: [], evKeep: !!opt.events, sides: {}, over: false, winner: null, reason: '', limit: scn.timeLimitSec || 600, stats: { shots: 0, hits: 0, blocked: 0, intercepted: 0, outOfArc: 0, illegalArcShots: 0, subsysHits: 0, envDamage: 0, shieldAbsorbed: 0, gravityInward: 0, hazardLosses: 0, craftLaunched: 0, verticalTime: 0, sectorHits: [0, 0, 0, 0, 0, 0], ordersUsed: {}, powerUsed: {} }, nid: 0 };
    for (const sd of scn.sides) {
      const side = { id: sd.side, faction: sd.faction, ai: sd.aiDifficulty || 'normal', formation: FORMS.includes(sd.formation) ? sd.formation : 'line', orders: (sd.orders || []).slice().sort((a, b2) => a.atSec - b2.atSec), oi: 0, morale: D.balance.morale.startMorale || 70, moraleEv: {}, surrendered: false, focus: null, ships: [], flagship: null };
      b.sides[sd.side] = side;
      side.mods = { dmg: 1, taken: 1, acc: 1, accIn: 1, guided: 1 }; side.tac = null; side.tacHist = []; side.manual = !!opt.turnMode;
      side.site = sd.site || null;   // defending a world, outpost or starbase: the fleet stands by it rather than retreating
      side.luck = opt.noLuck ? 0 : clamp(gauss(b.rnd) * LUCK_SIDE, -LUCK_CAP, LUCK_CAP);
      const list = [], fixed = []; sd.ships.forEach(sp => { for (let i = 0; i < (sp.count || 1); i++) (sp.atKm ? fixed : list).push(sp); });   // atKm: emplaced defences (stations, orbital batteries) sit at set offsets
      const fwd = sd.facing || [0, 0, sd.startKm[2] < 0 ? 1 : -1], f = norm(fwd), l = norm(cross([0, 1, 0], f));
      const spacing = Math.max(.9, ...list.map(sp => { const r = D.rigs[sp.shipId]; return r ? Math.max(r.dim[0], r.dim[2]) * 2.2 : 1; }));
      const slots = formationSlots(side.formation, list.length, spacing);
      const fixCount = {};
      fixed.forEach(sp => { const k = sp.shipId + ':' + sp.gameType, j = fixCount[k] = (fixCount[k] || 0) + 1; const n = sp.count || 1, ring = sp.ringKm || 0, a = 2 * Math.PI * (j - 1) / n; list.push(Object.assign({ _o: [sp.atKm[0] + ring * Math.cos(a), sp.atKm[1], sp.atKm[2] + ring * Math.sin(a)] }, sp)); slots.push(null); });
      list.forEach((sp, i) => {
        const o = sp._o || slots[i], p = add(sd.startKm, add(add(mul(l, o[0]), [0, o[1], 0]), mul(f, o[2])));
        const s = makeShip(D, b, sp, side, i, p, f); s.slot = o; if (sp.cloaked && s.canCloak && b.env.cloakAllowed !== false) { s.cloaked = true; s.shield = s.shield.map(() => 0); } s.luck = side.luck + (opt.noLuck ? 0 : clamp(gauss(b.rnd) * LUCK_SHIP, -.08, .08)); b.ships.push(s); side.ships.push(s);
      });
      side.flagship = side.ships.slice().sort((x, y) => y.H + y.atk - (x.H + x.atk))[0];
      side.spacing = spacing;
    }
    // line-of-fire blockers (asteroids, debris) from the environment table
    const bl = env.lineOfFireBlockers || [];
    if (bl.length) {
      const vol = 30 * 14 * 30;   // km^3 of the engagement box
      bl.forEach(x => {
        const m = D.env.models.find(mm => mm.assetId === x.assetId); if (!m) return;
        const n = Math.min(60, Math.round(x.densityPerKm3 * vol * .02));
        const r = (m.collision && m.collision.radius ? m.collision.radius : Math.max(m.dimensionsMetres.x, m.dimensionsMetres.z) / 2) / 1000 * 3;   // drawn 3x for readability; collision matches drawing
        for (let i = 0; i < n; i++) b.obstacles.push({ id: 'ob' + b.obstacles.length, assetId: x.assetId, pos: [(b.rnd() - .5) * 30, (b.rnd() - .5) * 8, (b.rnd() - .5) * 20], r, spin: b.rnd() });
      });
    }
    issueOrders(b, true);
    return b;
  }

  /* ---------- helpers ---------- */
  const enemiesOf = (b, s) => b.ships.filter(o => o.alive && o.status === 'active' && o.sideId !== s.sideId);
  const friendsOf = (b, s) => b.ships.filter(o => o.alive && o.status === 'active' && o.sideId === s.sideId && o !== s);
  const hullFrac = s => (s.struct + s.armour) / Math.max(1e-6, s.structMax + s.armourMax);
  const strength = s => s.atk * (.3 + .7 * hullFrac(s)) * (s.struct + s.armour + s.shield.reduce((a, c) => a + c, 0) / 6);
  function powerMult(b, s, k) { const p = b.D.balance.power.presets[s.power] || b.D.balance.power.presets.balanced; return (p.multipliers[k] || 1) * (k === 'auxiliary' ? 1 : (.6 + .4 * s.sub.reactor)); }
  function sensorRange(b, s) { return 24 * b.env.sensorRangeMult * (1 + (s.fprof.sensorRangeBonus || 0)) * (.5 + .5 * s.sub.sensors); }
  function visible(b, viewer, o) {
    const d = dist(viewer.pos, o.pos);
    if (o.cloaked && d > 2.5) return false;
    return d <= sensorRange(b, viewer) || o.firedUpon && d <= sensorRange(b, viewer) * 1.6;
  }
  function pickTarget(b, s, spec) {
    let E = enemiesOf(b, s).filter(o => visible(b, s, o));
    if (!E.length) return null;
    if (typeof spec === 'string' && spec.indexOf(':') > 0) {
      const [sid, k] = spec.split(':'); const t = b.sides[sid] && b.sides[sid].ships[+k]; if (t && t.alive && t.status === 'active') return t;
    }
    if (spec === 'weakest') return E.sort((a, c) => ((a.struct + a.armour) / a.H - (c.struct + c.armour) / c.H) || (dist(s.pos, a.pos) - dist(s.pos, c.pos)))[0];   // ties go to the nearest
    if (spec === 'largest') return E.sort((a, c) => c.H - a.H)[0];
    if (spec === 'flagship') { const fl = E.find(o => o.side.flagship === o); if (fl) return fl; }
    return E.sort((a, c) => dist(s.pos, a.pos) - dist(s.pos, c.pos))[0];
  }
  function maxRange(s) { let r = 0; for (const h of s.hps) if (h.cat !== 'point_defence') r = Math.max(r, h.w.rangeKm[1]); return r || 4; }
  function optRange(s) { let r = 0, n = 0; for (const h of s.hps) if (h.cat !== 'point_defence') { r += h.w.optimalKm * h.dps; n += h.dps; } return n ? r / n : 3; }
  function event(b, e) { if (b.evKeep) { e.t = b.t; b.ev.push(e); } }

  function issueOrders(b, initial) {
    for (const id in b.sides) {
      const side = b.sides[id];
      while (side.oi < side.orders.length && side.orders[side.oi].atSec <= b.t + 1e-9) {
        const o = side.orders[side.oi++], ord = ORDERS.includes(o.order) ? o.order : 'charge';
        b.stats.ordersUsed[ord] = (b.stats.ordersUsed[ord] || 0) + 1;
        if (ord === 'surrender') { side.surrendered = true; continue; }
        side.focus = null;
        side.ships.forEach(s => { if (s.alive && s.status === 'active') { s.order = ord; s.tspec = o.target || 'nearest'; s.state = {}; s.target = null; } });
        if (ord === 'ambush' && b.env.cloakAllowed !== false) side.ships.forEach(s => { s.cloaked = true; });
      }
    }
  }

  /* ---------- AI (fleet 1 Hz, ship 4 Hz) ---------- */
  function fleetAI(b, side) {
    const mine = side.ships.filter(s => s.alive && s.status === 'active'); if (!mine.length) return;
    const foes = b.ships.filter(s => s.alive && s.status === 'active' && s.sideId !== side.id);
    const my = mine.reduce((a, s) => a + strength(s), 0), th = foes.reduce((a, s) => a + strength(s), 0);
    const M = b.D.balance.morale, ev = M.events;
    if (th > my * 3 && !side.moraleEv.out) { side.moraleEv.out = 1; side.morale += ev.outnumbered_3_to_1; }
    if (my > th * 3 && !side.moraleEv.vic && foes.length) { side.moraleEv.vic = 1; side.morale += ev.victory_in_sight; }
    side.morale = clamp(side.morale, 0, 100);
    const st = moraleState(b, side);
    if (!side.manual && !NEVER_RETREAT[side.faction] && st.willSurrender && side.ai !== 'easy' && my < th * .25 && mine.length <= 2 && foes.length) side.surrendered = true;
    if (side.focus && (!side.focus.alive || side.focus.status !== 'active')) side.focus = null;
    mine.forEach(s => {
      const ret = s.fprof.retreatThreshold || .2;
      if (!side.manual && !s.isStation && !NEVER_RETREAT[s.fac] && !side.site && s.order !== 'retreat' && ((st.willRetreat && hullFrac(s) < .6) || (side.ai !== 'easy' && hullFrac(s) < ret && foes.length && th > my))) { s.order = 'retreat'; s.state = {}; }
    });
  }
  function moraleState(b, side) {
    const S = b.D.balance.morale.states; let best = 'broken';
    for (const k of ['steady', 'shaken', 'wavering', 'broken']) if (side.morale >= S[k].minMorale) { best = k; break; }
    return Object.assign({ key: best }, S[best]);
  }
  function shipAI(b, s) {
    const side = s.side;
    if (['focus_fire', 'assault'].includes(s.order)) {
      if (!side.focus) side.focus = pickTarget(b, s, s.order === 'assault' ? 'largest' : s.tspec);
      s.target = side.focus;
    } else if (!s.target || !s.target.alive || s.target.status !== 'active' || !visible(b, s, s.target)) {
      s.target = pickTarget(b, s, s.order === 'pursue' ? 'weakest' : s.tspec);
    } else if (b.rnd() < .05) {   // switch only to a clearly better target (keeps fire concentrated)
      const c = pickTarget(b, s, s.order === 'pursue' ? 'weakest' : s.tspec);
      if (c && c !== s.target && (s.tspec !== 'nearest' || dist(s.pos, c.pos) < dist(s.pos, s.target.pos) * .6)) s.target = c;
    }
    if (s.cloaked && s.state.ambushing && s.target && dist(s.pos, s.target.pos) < maxRange(s) * .6) {   // ambush strike: close unseen, decloak at short range
      s.cloaked = false; s.state.ambushing = false; s.ambushUntil = b.t + 6; event(b, { k: 'decloak', s: s.id });
    }
    if (s.order === 'ambush' && s.target && dist(s.pos, s.target.pos) < maxRange(s) * .85) {
      s.order = 'charge'; s.cloaked = false; s.ambushUntil = b.t + 6; event(b, { k: 'decloak', s: s.id });
    }
    if (s.order === 'hail' && s.firedUpon) s.order = 'charge';
    if ((s.order === 'ram' || s.order === 'board') && !s.target) s.order = 'charge';
  }

  /* ---------- movement ---------- */
  function desired(b, s) {
    const T = s.target, mr = maxRange(s), opt = optRange(s), side = s.side;
    let dir = null, spd = 1, rev = false;
    const fl = side.flagship && side.flagship.alive && side.flagship.status === 'active' ? side.flagship : null;
    const anyInRange = T && dist(s.pos, T.pos) < mr * 1.4;
    // keep formation until the fleet is engaged
    if (!s.state.engaged && fl && fl !== s && !['retreat', 'ram', 'board'].includes(s.order)) {
      if (anyInRange || (fl.target && dist(fl.pos, fl.target.pos) < maxRange(fl) * 1.4)) s.state.engaged = true;
      else {
        const slot = add(fl.pos, add(add(mul(fl.l, s.slot[0] - fl.slot[0]), mul(fl.u, s.slot[1] - fl.slot[1])), mul(fl.f, s.slot[2] - fl.slot[2])));
        const d = sub(slot, s.pos), dl = len(d);
        if (dl > .3) return { dir: norm(add(mul(norm(d), Math.min(1, dl)), fl.f)), spd: clamp(dl / 2, .3, 1.1) * 1 };
        return { dir: fl.f, spd: len(fl.vel) / Math.max(.01, s.mob.maxSpeedKmS || 1) };
      }
    }
    if (anyInRange) s.state.engaged = true;
    const toT = T ? sub(T.pos, s.pos) : null, dT = T ? len(toT) : 0;
    switch (s.order) {
      case 'hold_position': case 'repair': case 'hail': case 'ambush':
        return { dir: T ? norm(toT) : s.f, spd: 0 };
      case 'retreat': {
        const foes = enemiesOf(b, s); let away = s.f;
        if (foes.length) { const c = mul(foes.reduce((a, o) => add(a, o.pos), [0, 0, 0]), 1 / foes.length); away = norm(sub(s.pos, c)); }
        return { dir: norm(add(away, [0, .15, 0])), spd: 1 };
      }
      case 'escort': case 'screen': {
        const prot = fl && fl !== s ? fl : null;
        if (prot) {
          let goal = add(prot.pos, mul(prot.l, (s.idx % 2 ? 1 : -1) * 1.2));
          if (s.order === 'screen' && T) goal = add(prot.pos, mul(norm(sub(T.pos, prot.pos)), 1.8));
          const d = sub(goal, s.pos);
          if (len(d) > .6) return { dir: norm(d), spd: clamp(len(d) / 2, .3, 1) };
          return { dir: T ? norm(toT) : prot.f, spd: .2 };
        }
        if (!T) return { dir: s.f, spd: 0 };
        dir = norm(toT); spd = dT > opt ? 1 : 0; break;
      }
      default: break;
    }
    if (!T) {   // nothing on sensors: close on the enemy fleet's last known centre instead of drifting
      const foes = b.ships.filter(o => o.alive && o.status === 'active' && o.sideId !== s.sideId);
      if (!foes.length || ['hold_position', 'ambush', 'repair', 'hail'].includes(s.order)) return { dir: s.f, spd: 0 };
      const c = mul(foes.reduce((a, o) => add(a, o.pos), [0, 0, 0]), 1 / foes.length);
      return { dir: norm(sub(c, s.pos)), spd: .8 };
    }
    const n = norm(toT);
    const t0 = norm(cross([0, 1, 0], n));
    if (s.state.osign == null) {   // orbit outwards from our own fleet's centre (mirror-symmetric for both sides)
      const fr = side.ships.filter(o => o.alive), c = mul(fr.reduce((a, o) => add(a, o.pos), [0, 0, 0]), 1 / Math.max(1, fr.length));
      const k = dot(t0, sub(s.pos, c)); s.state.osign = Math.abs(k) > .05 ? Math.sign(k) : (s.idx % 2 ? 1 : -1);   // t0 already turns with the fleet, so no side factor (keeps mirrored battles symmetric)
    }
    const tang = mul(t0, s.state.osign);
    switch (s.order) {
      case 'circle': { const radial = (dT - opt) / Math.max(1, opt); dir = norm(add(add(mul(tang, 1), mul(n, clamp(radial * 2, -1, 1))), [0, Math.sin(b.t * .25 + s.idx * 2.1) * .45, 0])); spd = 1; break; }
      case 'strafe': {
        if (!s.state.pass) s.state.pass = 1;
        if (s.state.pass === 1) { dir = norm(add(n, mul(tang, .9 / Math.max(.5, dT)))); if (dT < 1.2) s.state.pass = 2; }
        else { dir = s.f; if (dT > opt * 1.3) s.state.pass = 1; }
        spd = 1; break;
      }
      case 'evade': {   // weave across the line of fire while keeping guns roughly bearing
        const radial = clamp((dT - opt * 1.1) / Math.max(1, opt) * 2, -1, 1), w = Math.sin(b.t * .9 + s.idx * 1.7);
        const bear = s.fwdShare > .5 ? Math.max(.12, s.arcHalf * .7) : 1.2;   // forward-armed ships weave inside their own firing arcs
        dir = norm(add(add(mul(n, Math.cos(w * bear)), mul(tang, Math.sin(w * bear))), [0, Math.cos(b.t * .7 + s.idx) * (s.fwdShare > .5 ? .05 : .25), 0]));
        if (radial < 0 && s.fwdShare > .5) return { dir, spd: -.45, rev: true };   // too close: back off with guns bearing
        spd = radial < 0 ? -.2 : .9; if (radial < 0) return { dir: norm(add(mul(n, -1), mul(tang, Math.sin(w)))), spd: .9 }; break; }
      case 'flank': {
        const side_ = s.idx % 2 ? 1 : -1;
        const goal = add(add(T.pos, add(mul(T.f, -opt * .75), mul(T.l, side_ * opt * .6))), [0, ((s.idx % 3) - 1) * opt * .4, 0]);   // flank from above, level or below
        const d = sub(goal, s.pos);
        if (len(d) > 1 && !s.state.flanked) { dir = norm(add(norm(d), mul(n, dT < opt * .7 ? -.6 : 0))); spd = 1; }
        else { s.state.flanked = true; const radial = (dT - opt) / Math.max(1, opt); dir = norm(add(mul(tang, side_ * .8), mul(n, clamp(radial * 2, -1, 1)))); spd = .8; }
        break;
      }
      case 'standoff': {
        const keep = mr * .85;
        if (dT > keep) { dir = n; spd = 1; }
        else if (dT < keep * .75) { dir = n; spd = -.35; rev = true; }   // back away while keeping guns on target
        else { dir = n; spd = 0; }
        break;
      }
      case 'ram': dir = n; spd = 1; break;
      case 'board': dir = n; spd = dT > .5 ? 1 : .2; break;
      default: {   // charge, assault, pursue, focus_fire (ships stack at different heights so dorsal and ventral mounts engage)
        let n2 = null;
        const close = s.order === 'pursue' ? opt * .4 : opt * .55;
        const alt = ((s.idx % 3) - 1) * Math.min(1.2, opt * .25); if (dT > close * 1.5 && alt) { const goal = add(T.pos, [0, alt, 0]); n2 = norm(sub(goal, s.pos)); }
        if (dT > close) { dir = n2 || n; const stopD = Math.pow(len(s.vel), 2) / (2 * Math.max(.02, s.mob.accelKmS2 || .1)); spd = dT - close < stopD * 1.3 ? clamp((dT - close) / Math.max(.3, stopD * 1.3), .25, 1) : 1; }
        else if (s.fwdShare > .5) { dir = norm(add(n, mul(tang, .25))); spd = .35; }   // forward-firing ships keep their bows on target
        else { dir = norm(add(mul(n, .2), tang)); spd = .6; }   // broadside ships present their side
      }
    }
    return { dir, spd, rev };
  }

  function move(b, s, dt) {
    if (!s.mob.maxSpeedKmS) { s.vel = [0, 0, 0]; return; }
    const want = s._want || desired(b, s);
    // separation from friends and obstacles
    let sep = [0, 0, 0];
    for (const o of b.ships) if (o !== s && o.alive && o.status === 'active') { const d = sub(s.pos, o.pos), l = len(d), r = (s.radius + o.radius) * 2.2 + .25; if (l < r && l > 1e-6) sep = add(sep, mul(d, (r - l) / (r * l))); }
    for (const o of b.obstacles) { const d = sub(s.pos, o.pos), l = len(d), r = o.r + s.radius + .3; if (l < r * 1.6 && l > 1e-6) sep = add(sep, mul(d, (r * 1.6 - l) / (r * l) * 2)); }
    let dir = len(sep) > 1e-6 ? norm(add(want.dir, mul(sep, 1.5))) : want.dir;
    const grav = b.env.gravity;
    if (grav) {   // steer away from the hazard when close
      const c = grav.centreKm || [0, 0, 0], r = dist(s.pos, c), keep = Math.max(6, (grav.eventHorizonKm || 1) * 6);
      if (r < keep) dir = norm(add(dir, mul(norm(sub(s.pos, c)), (keep - r) / keep * 2.5)));
    }
    if (Math.abs(dir[1]) > .7) dir = norm([dir[0], Math.sign(dir[1]) * .7, dir[2]]);
    const turn = (s.mob.turnDegS || 10) * Math.PI / 180 * (.4 + .6 * s.sub.thrusters) * s.crew.turnMult * dt;
    const nf = rotateTowards(s.f, dir, turn);
    // bank into turns (visual), keep up roughly world-up
    const yawRate = dot(cross(s.f, nf), [0, 1, 0]) / Math.max(dt, 1e-6);
    s.bank += (clamp(-yawRate * 2.5, -.6, .6) - s.bank) * Math.min(1, dt * 2);
    s.f = nf; s.l = norm(cross([0, 1, 0], s.f)); s.u = cross(s.f, s.l);
    const vmax = s.mob.maxSpeedKmS * b.env.speedMult * powerMult(b, s, 'propulsion') * (.25 + .75 * s.sub.propulsion);
    const target = want.rev ? mul(want.dir, want.spd * vmax) : mul(s.f, clamp(want.spd, 0, 1.1) * vmax);
    const dv = sub(target, s.vel), dvl = len(dv), acc = (s.mob.accelKmS2 || .1) * (.25 + .75 * s.sub.propulsion) * dt;
    s.vel = dvl > acc ? add(s.vel, mul(dv, acc / dvl)) : target;
    if (grav) {   // clamped inverse-square pull, integrated into velocity (ChatGPT patch v2, B3)
      const c = grav.centreKm || [0, 0, 0], r = dist(s.pos, c), rs = Math.max(r, grav.softeningRadiusKm || 2);
      const a = Math.min(grav.maxAccelerationKmS2 || .2, (grav.accelerationAtReferenceKmS2 || .02) * Math.pow(grav.referenceRadiusKm || 10, 2) / (rs * rs));
      s.vel = add(s.vel, mul(norm(sub(c, s.pos)), a * dt)); b.stats.gravityInward += a * dt;
    }
    s.pos = add(s.pos, mul(s.vel, dt));
    if (Math.abs(s.f[1]) > .25) b.stats.verticalTime += dt;
    if (grav && dist(s.pos, grav.centreKm || [0, 0, 0]) < (grav.eventHorizonKm || 1)) { b.stats.hazardLosses++; event(b, { k: 'hazard', s: s.id, at: s.pos.slice() }); destroy(b, s, null); s.status = 'destroyed'; }
  }

  /* ---------- compound collision (rig hull boxes) ---------- */
  function qinv(q, v) {   // rotate v by the conjugate of unit quaternion q [x,y,z,w]
    const x = -q[0], y = -q[1], z = -q[2], w = q[3];
    const ix = w * v[0] + y * v[2] - z * v[1], iy = w * v[1] + z * v[0] - x * v[2], iz = w * v[2] + x * v[1] - y * v[0], iw = -x * v[0] - y * v[1] - z * v[2];
    return [ix * w + iw * -x + iy * -z - iz * -y, iy * w + iw * -y + iz * -x - ix * -z, iz * w + iw * -z + ix * -y - iy * -x];
  }
  function insideHull(T, p, margin) {
    const d = sub(p, T.pos);
    if (len(d) > T.radius * 1.3 + margin) return false;
    const boxes = T.rig && T.rig.col; if (!boxes || !boxes.length) return len(d) < T.radius + margin;
    const lp = [dot(d, T.l), dot(d, T.u), dot(d, T.f)];
    for (const bx of boxes) {
      const q = qinv(bx[2], sub(lp, bx[0]));
      if (Math.abs(q[0]) <= bx[1][0] + margin && Math.abs(q[1]) <= bx[1][1] + margin && Math.abs(q[2]) <= bx[1][2] + margin) return true;
    }
    return false;
  }
  function surfacePoint(T, from) {   // where a shot from 'from' meets the hull boxes (binary search along the line to the centre)
    const dir = norm(sub(from, T.pos)); let lo = 0, hi = T.radius * 1.3 + .05;
    if (!T.rig || !T.rig.col || !T.rig.col.length) return add(T.pos, mul(dir, T.radius * .6));
    for (let i = 0; i < 9; i++) { const m = (lo + hi) / 2; if (insideHull(T, add(T.pos, mul(dir, m)), 0)) lo = m; else hi = m; }
    return add(T.pos, mul(dir, lo));
  }

  /* ---------- weapons ---------- */
  function hpWorld(s, h) { return toWorld(s, h.pos); }
  function inArc(s, h, worldPoint) {
    const p = hpWorld(s, h), d = norm(sub(worldPoint, p)), ld = toLocalDir(s, d);
    const x = dot(ld, h.f), y = dot(ld, h.r), z = dot(ld, h.u);
    const yaw = Math.atan2(y, x), pitch = Math.asin(clamp(z, -1, 1));
    return yaw >= h.yaw[0] && yaw <= h.yaw[1] && pitch >= h.pitch[0] && pitch <= h.pitch[1];
  }
  function blocked(b, p, q) {
    for (const o of b.obstacles) {
      const d = sub(q, p), L2 = dot(d, d); if (L2 < 1e-9) continue;
      const t = clamp(dot(sub(o.pos, p), d) / L2, 0, 1), c = add(p, mul(d, t));
      if (dist(c, o.pos) < o.r) return o;
    }
    return null;
  }
  function hitChance(b, s, h, T, d, tier) {
    const w = h.w;
    let acc = w.baseAccuracy + (tier.accuracyAdd || 0);
    const r0 = w.optimalKm * (tier.rangeMult || 1), r1 = w.rangeKm[1] * (tier.rangeMult || 1);
    const rf = d <= r0 ? 1 : 1 - .45 * (d - r0) / Math.max(.01, r1 - r0);
    const rel = sub(T.vel, s.vel), lat = len(sub(rel, mul(norm(sub(T.pos, s.pos)), dot(rel, norm(sub(T.pos, s.pos))))));
    const omega = lat / Math.max(.05, d) * 180 / Math.PI, trk = Math.max(4, Math.min(w.trackingDegPerSec || 30, h.track || 30) * 1.5);
    const tf = Math.max(.35, 1 / (1 + Math.pow(omega / trk, 2)));
    const cls = (w.vsClass && w.vsClass[T.sizeClass]) || 1;
    const ms = moraleState(b, s.side).accuracyMult;
    let p = acc * rf * tf * Math.min(1.2, cls) * s.crew.accuracyMult * ms * (.7 + .3 * s.sub.sensors) * b.env.accuracyMult;
    if (T.order === 'evade') p *= .72;
    if (s.order === 'evade') p *= .85;
    if (b.t < s.ambushUntil) p *= 1.5;
    if (T.cloaked) p *= .5;
    p *= 1 + (s.luck || 0) * .5;
    p *= (s.side.mods ? s.side.mods.acc : 1) * (T.side.mods ? T.side.mods.accIn : 1);
    return clamp(p, .02, .98);
  }
  function sectorOf(T, fromPoint) {
    const ld = toLocalDir(T, norm(sub(fromPoint, T.pos)));
    const ax = [Math.abs(ld[0]), Math.abs(ld[1]), Math.abs(ld[2])];
    if (ax[2] >= ax[0] && ax[2] >= ax[1]) return ld[2] >= 0 ? 0 : 1;
    if (ax[0] >= ax[1]) return ld[0] >= 0 ? 2 : 3;
    return ld[1] >= 0 ? 4 : 5;
  }
  function applyDamage(b, s, T, dmg, w, fromPoint) {
    if (dmg <= 0 || !T.alive) return;
    const sec = sectorOf(T, fromPoint); b.stats.sectorHits[sec]++;
    if (T.firstHitSector == null) T.firstHitSector = SECT[sec];
    T.lastHit = b.t; T.firedUpon = true; if (T.cloaked) { T.cloaked = false; }
    let d = dmg * ((w.vsClass && w.vsClass[T.sizeClass]) || 1);
    if (s && s.side && s.side.mods) d *= s.side.mods.dmg * (w.delivery === 'guided' ? s.side.mods.guided : 1);
    if (T.side.mods) d *= T.side.mods.taken;
    const sm = b.env.shieldMult;
    if (sm > 0 && T.shield[sec] > 0) {
      const byp = w.shieldBypass || 0, onShield = d * (1 - byp) * (w.shieldMult || 1);
      const absorbed = Math.min(T.shield[sec], onShield);
      T.shield[sec] -= absorbed; b.stats.shieldAbsorbed += absorbed;
      d = d * byp + (onShield - absorbed) / Math.max(.05, (w.shieldMult || 1));
      if (T.shield[sec] <= 0 && !T.side.moraleEv['sd' + T.id]) { T.side.moraleEv['sd' + T.id] = 1; T.side.morale += b.D.balance.morale.events.shields_down / Math.max(1, T.side.ships.length); event(b, { k: 'shieldDown', s: T.id, sec }); }
      event(b, { k: 'shieldHit', s: T.id, sec, at: fromPoint });
    }
    if (d > 0 && T.armour > 0) { const k = Math.max(.05, (w.armourMult || 1) * (1 - T.armRed)); const a = Math.min(T.armour, d * k); T.armour -= a; d -= a / k; }
    if (d > 0) {
      const hd = d * (w.hullMult || 1);
      T.struct -= hd;
      // subsystem damage
      if (T.rig && T.rig.z.length && b.rnd() < .3 * (w.subsystemMult || 1) * (b.rnd() < (w.critChance || .05) ? 2 : 1)) {
        const z = T.rig.z[Math.floor(b.rnd() * T.rig.z.length)], k = mapSub(z[0]), loss = clamp(hd / Math.max(.5, T.H * .12), .05, .6);
        if (k) T.sub[k] = Math.max(0, T.sub[k] - loss);
        if (T.zoneHp[z[1]] != null) T.zoneHp[z[1]] = Math.max(0, T.zoneHp[z[1]] - loss);
        b.stats.subsysHits++; event(b, { k: 'subsystem', s: T.id, zone: z[1], sub: z[0] });
      }
    }
    T.dmgTaken += dmg; s.dmgDealt += dmg;
    if (T.struct <= 0) destroy(b, T, s);
  }
  function mapSub(n) {
    if (/propulsion|engine|drive/.test(n)) return 'propulsion';
    if (/thruster/.test(n)) return 'thrusters';
    if (/shield/.test(n)) return 'shields';
    if (/reactor/.test(n)) return 'reactor';
    if (/sensor|comms/.test(n)) return 'sensors';
    if (/command|bridge/.test(n)) return 'command';
    if (/damage_control/.test(n)) return 'damage_control';
    return null;
  }
  function destroy(b, T, by) {
    if (!T.alive) return;
    T.alive = false; T.status = 'destroyed'; T.struct = 0;
    if (by) by.kills++;
    const side = T.side, ev = b.D.balance.morale.events;
    side.morale += (side.flagship === T ? ev.flagship_lost : 0) + ev.ally_destroyed * Math.min(1, 4 / Math.max(1, side.ships.length));
    const kind = T.sub.reactor < .5 ? 'explosion_reactor' : (T.sizeClass === 'large' || T.sizeClass === 'station') ? 'explosion_large' : 'explosion_small';
    event(b, { k: 'destroyed', s: T.id, kind, at: T.pos.slice() });
  }

  function fire(b, s, dt) {
    if (s.order === 'repair' || s.order === 'hail' || s.cloaked || (s.cloakAt && b.t < s.cloakAt)) return;   // a cloaked ship must decloak to fire
    const foes = enemiesOf(b, s).filter(o => visible(b, s, o));
    const incoming = b.proj.filter(p => p.alive && p.sideId !== s.sideId && p.w.interceptable !== false && dist(p.pos, s.pos) < 3.5);
    for (const h of s.hps) {
      h.totalTime += dt;
      h.cd -= dt * (s.crew.reloadRateMult || 1);
      const zf = h.zone && s.zoneHp[h.zone] != null ? s.zoneHp[h.zone] : 1;
      if (zf < .2) continue;
      const tier = tierOf(h.w, b.research);
      const r1 = h.w.rangeKm[1] * (tier.rangeMult || 1), r0 = h.w.rangeKm[0] || 0;
      // choose a target in arc: point defence prefers incoming ordnance
      let T = null, P = null;
      if (h.cat === 'point_defence' && incoming.length) {
        P = incoming.find(p => dist(p.pos, hpWorld(s, h)) < Math.min(r1, 3.5) && inArc(s, h, p.pos));
      }
      if (!P) {
        const pref = s.target && s.target.alive ? [s.target].concat(foes) : foes;
        if (h.dps > 0) for (const o of pref) { const d = dist(hpWorld(s, h), o.pos); if (d <= r1 + o.radius && d >= r0 * .5 && inArc(s, h, o.pos)) { T = o; break; } }   // zero-damage point defence never wastes time on ships
      }
      if (T || P) h.inArcTime += dt; else if (s.target && dist(s.pos, s.target.pos) < r1) b.stats.outOfArc += dt;
      if (h.cd > 0 || (!T && !P)) continue;
      const cyc = (h.w.cycleSec || 2) * (tier.cycleMult || 1);
      h.cd = cyc;
      const pw = powerMult(b, s, 'weapons') * (.5 + .5 * zf);
      const shotDmg = h.dps * cyc * pw * (1 + (s.luck || 0)) / Math.max(1, h.w.burst || 1);
      const from = hpWorld(s, h);
      if (P) {   // intercept ordnance
        for (let i = 0; i < (h.w.burst || 1); i++) if (b.rnd() < (h.w.baseAccuracy || .7) * .9 * s.crew.accuracyMult) { P.alive = false; b.stats.intercepted++; event(b, { k: 'intercept', s: s.id, hp: h.k, at: P.pos.slice(), p: P.id }); break; }
        event(b, { k: 'shot', s: s.id, hp: h.k, w: h.wid, from, to: P.pos.slice(), hit: !P.alive, pd: 1 });
        continue;
      }
      const d = dist(from, T.pos);
      if (h.w.delivery === 'craft' && s.rig && s.rig.bays.length) {   // strike craft leave from the launch bays, not the hardpoint
        for (let i = 0; i < (h.w.burst || 1); i++) {
          const bay = s.rig.bays[(s.state.bay = ((s.state.bay || 0) + 1) % s.rig.bays.length)], pos = toWorld(s, bay);
          const p = { id: 'p' + (b.nid++), sideId: s.sideId, src: s, w: h.w, wid: h.wid, pos, vel: mul(s.f, .4), tgt: T, dmg: shotDmg, alive: true, born: b.t, life: 60, hc: hitChance(b, s, h, T, d, tier), craft: true, passes: 3, phase: 'in' };
          b.proj.push(p); b.stats.shots++; b.stats.craftLaunched++; s.shots++;
          event(b, { k: 'launch', s: s.id, p: p.id, w: h.wid, craft: 1 });
        }
        continue;
      }
      if (['guided', 'mine', 'craft'].includes(h.w.delivery)) {
        for (let i = 0; i < (h.w.burst || 1); i++) {
          const p = { id: 'p' + (b.nid++), sideId: s.sideId, src: s, w: h.w, wid: h.wid, pos: from.slice(), vel: mul(s.f, Math.max(.3, (h.w.projectileSpeedKmS || 1) * .5)), tgt: T, dmg: shotDmg, alive: true, born: b.t, life: (r1 * 1.6) / Math.max(.2, h.w.projectileSpeedKmS || 1) + 4, hc: hitChance(b, s, h, T, d, tier), mine: h.w.delivery === 'mine' };
          if (p.mine) { p.vel = [0, 0, 0]; p.pos = add(s.pos, mul(norm(sub(T.pos, s.pos)), Math.min(d * .6, 2))); p.life = 90; }
          b.proj.push(p); b.stats.shots++; s.shots++;
          event(b, { k: 'launch', s: s.id, hp: h.k, p: p.id, w: h.wid });
        }
        continue;
      }
      const ob = blocked(b, from, T.pos);
      for (let i = 0; i < (h.w.burst || 1); i++) {
        b.stats.shots++; s.shots++;
        if (ob) { b.stats.blocked++; event(b, { k: 'shot', s: s.id, hp: h.k, w: h.wid, from, to: ob.pos.slice(), hit: false, blocked: ob.id }); continue; }
        const hit = b.rnd() < hitChance(b, s, h, T, d, tier);
        const to = hit ? surfacePoint(T, from) : add(T.pos, [(b.rnd() - .5) * T.radius * 4, (b.rnd() - .5) * T.radius * 3, (b.rnd() - .5) * T.radius * 4]);
        event(b, { k: 'shot', s: s.id, hp: h.k, w: h.wid, from, to, hit, tgt: T.id, travel: h.w.projectileSpeedKmS ? d / h.w.projectileSpeedKmS : 0 });
        if (hit) { b.stats.hits++; s.hits++; applyDamage(b, s, T, shotDmg, h.w, from); if (!T.alive) break; }
        if (!inArc(s, h, T.pos)) b.stats.illegalArcShots++;   // independent re-check at the moment of firing
      }
    }
  }
  function stepProjectiles(b, dt) {
    for (const p of b.proj) {
      if (!p.alive) continue;
      if (b.t - p.born > p.life) { p.alive = false; continue; }
      if (p.mine) {
        const E = b.ships.find(o => o.alive && o.status === 'active' && o.sideId !== p.sideId && dist(o.pos, p.pos) < Math.max(.4, (p.w.areaRadiusKm || .3) + o.radius));
        if (E) { p.alive = false; event(b, { k: 'impact', p: p.id, at: p.pos.slice(), w: p.wid }); b.ships.filter(o => o.alive && o.sideId !== p.sideId && dist(o.pos, p.pos) < (p.w.areaRadiusKm || .3) + o.radius + .2).forEach(o => applyDamage(b, p.src, o, p.dmg, p.w, p.pos)); }
        continue;
      }
      const T = p.tgt;
      if (!T || !T.alive || T.status !== 'active') { p.vel = mul(p.vel, 1); p.pos = add(p.pos, mul(p.vel, dt)); continue; }
      const sp = p.w.projectileSpeedKmS || 1, want = mul(norm(sub(T.pos, p.pos)), sp);
      p.vel = add(p.vel, mul(sub(want, p.vel), Math.min(1, dt * 2.5)));
      p.pos = add(p.pos, mul(p.vel, dt));
      const ob = blocked(b, p.pos, add(p.pos, mul(p.vel, dt)));
      if (ob) { p.alive = false; b.stats.blocked++; event(b, { k: 'impact', p: p.id, at: p.pos.slice(), w: p.wid, blocked: ob.id }); continue; }
      if (p.craft) { stepCraft(b, p, T, dt); continue; }
      if (insideHull(T, p.pos, .06)) {
        p.alive = false;
        const hit = b.rnd() < Math.max(.35, p.hc);
        event(b, { k: 'impact', p: p.id, at: p.pos.slice(), w: p.wid, hit, tgt: T.id });
        if (hit) { b.stats.hits++; p.src.hits++; applyDamage(b, p.src, T, p.dmg, p.w, sub(p.pos, mul(norm(p.vel), .5))); }
      }
    }
    if (b.proj.length > 400 || (b.nid % 50 === 0)) b.proj = b.proj.filter(p => p.alive);
  }

  function stepCraft(b, p, T, dt) {   // a wing makes up to three attack runs, each worth a third of its payload
    const sp = p.w.projectileSpeedKmS || .8, toT = sub(T.pos, p.pos), d = len(toT);
    let want = p.phase === 'in' ? mul(norm(toT), sp) : mul(norm(sub(p.pos, T.pos)), sp);
    p.vel = add(p.vel, mul(sub(want, p.vel), Math.min(1, dt * 3))); p.pos = add(p.pos, mul(p.vel, dt));
    if (p.phase === 'in' && d < T.radius + .35) {
      const hit = b.rnd() < Math.max(.3, p.hc);
      event(b, { k: 'impact', p: p.id, at: p.pos.slice(), w: p.wid, hit, tgt: T.id, craft: 1 });
      if (hit) { b.stats.hits++; p.src.hits++; applyDamage(b, p.src, T, p.dmg / 3, p.w, sub(p.pos, mul(norm(p.vel), .4))); }
      p.passes--; p.phase = 'out'; if (p.passes <= 0) p.alive = false;
    } else if (p.phase === 'out' && d > 2.2) p.phase = 'in';
  }

  /* ---------- special orders, upkeep ---------- */
  function upkeep(b, s, dt) {
    // shields recharge (not while disabled by environment)
    if (s.cloakAt && b.t >= s.cloakAt) { s.cloakAt = 0; if (s.alive) { s.cloaked = true; event(b, { k: 'cloak', s: s.id }); } }
    if (s.cloaked || s.cloakAt) { for (let i = 0; i < 6; i++) s.shield[i] = 0; }   // shields are dropped to cloak
    const rech = s.cloaked || s.cloakAt ? 0 : b.t - s.lastHit > 3 ? s.rech * powerMult(b, s, 'shields') * s.sub.shields : 0;   // generators recover only after 3 s without a hit
    for (let i = 0; i < 6; i++) s.shield[i] = Math.min(s.maxShield[i], s.shield[i] + s.maxShield[i] * rech * dt);
    // damage control
    const dc = .004 * s.crew.damageControlMult * s.sub.damage_control * (s.order === 'repair' ? 4 : 1) * powerMult(b, s, 'auxiliary');
    for (const k in s.sub) s.sub[k] = Math.min(1, s.sub[k] + dc * dt);
    for (const k in s.zoneHp) s.zoneHp[k] = Math.min(1, s.zoneHp[k] + dc * dt);
    if (s.order === 'repair') s.armour = Math.min(s.armourMax, s.armour + s.armourMax * .01 * dt);
    // environment hull damage (fraction of hull per minute)
    if (b.env.hullDamagePerMinute) { const d = s.H * b.env.hullDamagePerMinute / 60 * dt; s.struct -= d; b.stats.envDamage += d; if (s.struct <= 0) destroy(b, s, null); }
    // ram / board resolution
    const T = s.target;
    if (T && T.alive && T.status === 'active') {
      const d = dist(s.pos, T.pos);
      if (s.order === 'ram' && d < s.radius + T.radius * 1.3 && insideHull(T, add(s.pos, mul(s.f, s.radius * .8)), .05)) {
        const e = .5 * Math.min(s.mass, T.mass) / 100;   // scaled collision energy
        const dmgT = T.H * clamp(e * .4, .15, .9) * (s.side.mods ? s.side.mods.dmg : 1) * (T.side.mods ? T.side.mods.taken : 1), dmgS = s.H * clamp(e * .3, .1, .8);
        event(b, { k: 'ram', s: s.id, tgt: T.id, at: T.pos.slice() });
        T.struct -= dmgT; s.struct -= dmgS; if (T.struct <= 0) destroy(b, T, s); if (s.struct <= 0) destroy(b, s, T);
        s.order = 'charge';
      }
      if (s.order === 'board' && d < .6) {
        const sec = sectorOf(T, s.pos);
        if (T.shield[sec] <= 0 || b.env.shieldMult === 0) {
          s.state.board = (s.state.board || 0) + dt;
          if (s.state.board > 5) {
            s.state.board = 0;
            const str = (s.fprof.boardingStrength || 0) + .1, def = hullFrac(T);
            if (b.rnd() < str * (1.2 - def)) { T.status = 'captured'; T.alive = false; event(b, { k: 'captured', s: T.id, by: s.id }); }
          }
        }
      }
    }
    // retreat out of the arena
    if (s.order === 'retreat' && len(s.pos) > ARENA) { s.status = 'escaped'; s.alive = false; event(b, { k: 'escaped', s: s.id }); }
  }

  function checkEnd(b) {
    const act = {}; for (const id in b.sides) act[id] = b.sides[id].ships.some(s => s.alive && s.status === 'active') && !b.sides[id].surrendered;
    const ids = Object.keys(act), live = ids.filter(i => act[i]);
    if (live.length <= 1) {
      b.over = true; b.winner = live.length ? live[0] : 'draw';
      b.reason = live.length ? 'field held' : 'mutual destruction';
      for (const id of ids) if (b.sides[id].surrendered && live.length) b.reason = 'surrender';
      return true;
    }
    if (b.t >= b.limit) { b.over = true; b.winner = 'draw'; b.reason = 'time limit'; return true; }
    return false;
  }

  function step(b, dt) {
    if (b.over) return;
    if (b.evKeep && b.ev.length > 3000) b.ev.splice(0, b.ev.length - 2000);
    issueOrders(b);
    const tick = Math.floor(b.t * 4), prev = Math.floor((b.t - dt) * 4);
    if (Math.floor(b.t) !== Math.floor(b.t - dt) || b.t === 0) for (const id in b.sides) fleetAI(b, b.sides[id]);
    for (const s of b.ships) if (s.alive && s.status === 'active') { if (tick !== prev || b.t === 0) shipAI(b, s); }
    // simultaneous movement: every ship decides from the same snapshot, then all move; fire order is shuffled each tick
    for (const s of b.ships) if (s.alive && s.status === 'active') s._want = s.mob.maxSpeedKmS ? desired(b, s) : null;
    for (const s of b.ships) if (s.alive && s.status === 'active') move(b, s, dt);
    const ord = b.ships.filter(s => s.alive && s.status === 'active');
    for (let i = ord.length - 1; i > 0; i--) { const j = Math.floor(b.rnd() * (i + 1)); const t = ord[i]; ord[i] = ord[j]; ord[j] = t; }
    for (const s of ord) if (s.alive && s.status === 'active') fire(b, s, dt);
    stepProjectiles(b, dt);
    for (const s of b.ships) if (s.alive && s.status === 'active') { upkeep(b, s, dt); b.stats.powerUsed[s.power] = (b.stats.powerUsed[s.power] || 0) + dt; }
    b.t += dt;
    checkEnd(b);
  }

  function summary(b) {
    const out = { winner: b.winner, reason: b.reason, t: +b.t.toFixed(1), sides: {}, stats: b.stats };
    for (const id in b.sides) {
      const S = b.sides[id].ships;
      out.sides[id] = {
        ships: S.length, survived: S.filter(s => s.status === 'active').length, destroyed: S.filter(s => s.status === 'destroyed').length,
        escaped: S.filter(s => s.status === 'escaped').length, captured: S.filter(s => s.status === 'captured').length, surrendered: b.sides[id].surrendered,
        morale: Math.round(b.sides[id].morale), luck: +(b.sides[id].luck || 0).toFixed(3), shots: S.reduce((a, s) => a + s.shots, 0), hits: S.reduce((a, s) => a + s.hits, 0),
        dmgDealt: S.reduce((a, s) => a + s.dmgDealt, 0), hullLeft: S.filter(s => s.status === 'active').reduce((a, s) => a + hullFrac(s), 0),
        arcUptime: (() => { let a = 0, t = 0; S.forEach(s => s.hps.forEach(h => { if (h.cat !== 'point_defence') { a += h.inArcTime; t += h.totalTime; } })); return t ? a / t : 0; })(),
        subsystems: S.map(s => Object.assign({}, s.sub)), firstHit: S.map(s => s.firstHitSector)
      };
    }
    return out;
  }
  function run(scn, D, opt = {}) {
    const b = create(scn, D, opt), dt = opt.dt || .1;
    while (!b.over) step(b, dt);
    return summary(b);
  }


  /* ---------- turn-based command: one fleet tactic per turn ----------
     Tiers: 3 top (big damage, exposed), 2 mid (balanced), 1 low (protective).
     Classes form a hidden wheel (BotF order): A assault beats M manoeuvre, M beats R ranged/circling, R beats A; D defensive soaks damage
     and punishes top-tier attacks. Players are never told the wheel. */
  const TURN_SEC = 12;
  const TACTICS = {
    alpha_strike:   { n: 'Alpha strike',          tier: 3, cls: 'A', order: 'focus_fire', target: 'largest', power: 'max_firepower', dmg: 1.27, taken: 1.2, d: 'Every gun on their biggest ship. Shields are thin while the weapons draw power.' },
    torpedo_barrage:{ n: 'Torpedo barrage',       tier: 3, cls: 'R', order: 'standoff', target: 'largest', power: 'max_firepower', dmg: 0.92, guided: 1.7, taken: 1.15, needs: 'guided', d: 'Empty the launchers from range. Beams are slow while the tubes reload.' },
    close_assault:  { n: 'Close assault',         tier: 3, cls: 'A', order: 'charge', target: 'nearest', power: 'max_firepower', form: 'wedge', dmg: 1.22, taken: 1.25, d: 'Drive into point-blank range and break their line.' },
    flagship_hunt:  { n: 'Flagship hunt',         tier: 3, cls: 'M', order: 'focus_fire', target: 'flagship', power: 'max_mobility', dmg: 1.22, taken: 1.15, d: 'Slip past the escorts and go for the command ship.' },
    flanking:       { n: 'Flanking attack',       tier: 2, cls: 'M', order: 'flank', target: 'nearest', power: 'balanced', dmg: 1.17, taken: 1.0, d: 'Swing wide and hit their weaker side shields.' },
    strafing:       { n: 'Strafing run',          tier: 2, cls: 'M', order: 'strafe', target: 'nearest', power: 'max_mobility', dmg: 1.12, taken: .95, d: 'Fast passes that are hard to track.' },
    pick_off:       { n: 'Pick off the wounded',  tier: 2, cls: 'R', order: 'focus_fire', target: 'weakest', power: 'balanced', dmg: 1.17, taken: 1.0, d: 'Finish damaged ships before they can repair.' },
    broadside:      { n: 'Broadside line',        tier: 2, cls: 'R', order: 'circle', target: 'nearest', power: 'balanced', form: 'line', dmg: 1.17, taken: 1.0, d: 'Turn side-on and bring every battery to bear.' },
    hold_fire:      { n: 'Hold and fire',         tier: 1, cls: 'D', order: 'hold_position', target: 'nearest', power: 'defensive', dmg: .8, taken: .75, d: 'Stand firm with shields up and let them come to you.' },
    standoff:       { n: 'Standoff bombardment',  tier: 1, cls: 'R', order: 'standoff', target: 'nearest', power: 'balanced', dmg: .85, taken: .8, d: 'Keep your distance and wear them down.' },
    evasive:        { n: 'Evasive fire',          tier: 1, cls: 'D', order: 'evade', target: 'nearest', power: 'max_mobility', dmg: .7, taken: .65, d: 'Weave and dodge, firing when you can.' },
    screen_damaged: { n: 'Screen the damaged',    tier: 1, cls: 'D', order: 'screen', target: 'nearest', power: 'defensive', dmg: .75, taken: .75, repair: true, d: 'Healthy ships cover the damaged while they repair.' },
    // cloaking (any fleet with cloak-capable ships)
    engage_cloak:   { n: 'Engage cloak',          tier: 1, cls: 'D', order: 'hold_position', target: 'nearest', power: 'defensive', dmg: .7, taken: 1.0, needs: 'cloakable', cloak: 'engage', d: 'Cloak-capable ships drop their shields and vanish over the next few seconds. They are exposed until it completes.' },
    ambush_strike:  { n: 'Ambush strike',         tier: 3, cls: 'M', order: 'charge', target: 'largest', power: 'max_firepower', dmg: 1.22, taken: 1.0, needs: 'cloaked', cloak: 'ambush', d: 'Cloaked ships close unseen and decloak at point-blank range.' },
    // race tactics
    shadow_flank:   { n: 'Shadow flank',          tier: 2, cls: 'M', fac: 'spy', order: 'flank', target: 'weakest', power: 'silent_running', dmg: 1.22, acc: 1.1, taken: .95, d: 'Run silent around their flank and strike the weak.' },
    vanish:         { n: 'Vanish and reposition', tier: 1, cls: 'D', fac: 'spy', order: 'evade', target: 'nearest', power: 'silent_running', dmg: .5, taken: .7, accIn: .7, d: 'Go dark and slip out of their firing solutions.' },
    boarding:       { n: 'Boarding assault',      tier: 3, cls: 'A', fac: 'atk', order: 'board', target: 'largest', power: 'max_mobility', dmg: 1.02, taken: 1.25, d: 'Close in, batter their shields and send the boarding parties across.' },
    ramming:        { n: 'Ramming run',           tier: 3, cls: 'A', fac: 'atk', order: 'ram', target: 'largest', power: 'max_mobility', dmg: 0.92, taken: 1.3, d: 'Glory awaits. Use the hull itself as a weapon.' },
    iron_charge:    { n: 'Iron charge',           tier: 2, cls: 'A', fac: 'atk', order: 'charge', target: 'nearest', power: 'max_firepower', form: 'wedge', dmg: 1.27, taken: 1.1, d: 'A disciplined charge at the nearest enemy.' },
    lightning_raid: { n: 'Lightning raid',        tier: 3, cls: 'M', fac: 'cr', order: 'strafe', target: 'weakest', power: 'max_mobility', dmg: 1.22, taken: 1.1, d: 'Overwhelming speed: hit, turn and hit again.' },
    hit_and_run:    { n: 'Hit and run',           tier: 2, cls: 'M', fac: 'cr', order: 'strafe', target: 'nearest', power: 'max_mobility', dmg: 1.17, taken: .9, d: 'Strike and pull back before they respond.' },
    jamming:        { n: 'Jamming screen',        tier: 1, cls: 'D', fac: 'cr', order: 'evade', target: 'nearest', power: 'defensive', dmg: .8, taken: .85, accIn: .75, d: 'Flood their sensors with false returns.' },
    coordinated:    { n: 'Coordinated fire',      tier: 3, cls: 'R', fac: 'dip', order: 'focus_fire', target: 'nearest', power: 'max_firepower', dmg: 1.12, acc: 1.25, taken: 1.1, d: 'Sensor-linked volleys from every ship at once.' },
    harmonics:      { n: 'Shield harmonics',      tier: 1, cls: 'D', fac: 'dip', order: 'hold_position', target: 'nearest', power: 'defensive', dmg: .7, taken: .7, shieldBoost: .3, d: 'Retune the shields: a third of their strength returns at once.' },
    hail:           { n: 'Hail',                  tier: 0, cls: 'D', order: 'hail', target: 'nearest', power: 'defensive', dmg: .9, taken: 1.0, hail: true, d: 'Offer a ceasefire. If they are holding back too, the battle ends.' },
    bastion_advance:{ n: 'Bastion advance',       tier: 3, cls: 'A', fac: 'ord', order: 'charge', target: 'nearest', power: 'defensive', form: 'line', dmg: 1.17, taken: 1.0, d: 'Advance in an armoured line that refuses to break.' },
    disciplined:    { n: 'Disciplined broadside', tier: 2, cls: 'R', fac: 'ord', order: 'circle', target: 'largest', power: 'balanced', form: 'line', dmg: 1.22, taken: .95, d: 'Measured, ordered broadsides on their heaviest ship.' },
    fortress:       { n: 'Fortress line',         tier: 1, cls: 'D', fac: 'ord', order: 'hold_position', target: 'nearest', power: 'defensive', form: 'line', dmg: .8, taken: .6, d: 'Lock shields and armour together. Very hard to break.' },
    // always available
    flee:           { n: 'Flee',                  tier: 0, cls: 'F', order: 'retreat', target: 'nearest', power: 'emergency_withdrawal', dmg: .3, taken: 1.0, d: 'Break off and run. Faster ships are more likely to escape.' },
    surrender:      { n: 'Surrender',             tier: 0, cls: 'S', d: 'Strike your colours. Your remaining ships are captured.' }
  };
  // Wheel follows Birth of the Federation's own order descriptions (in-game text): Charge beats Flyby and Strafe, loses to Circle and Harry;
  // Circle/Harry beats Assault and Charge, loses to Flyby and Strafe. So assault > manoeuvre (strafe/flank) > ranged/circling > assault.
  const BEATS = { A: 'M', M: 'R', R: 'A' };
  const WHEEL = { adv: 1.15, dis: .90 };   // counter-wheel damage factors: chosen over 1.25/0.85 by seeded comparison (Dec 2026): a counter still wins ~69% of even fights, but two fewer ships cancel it
  let CALFRAC = .5;                        // share of per-faction calibration applied (1 = full, 0 = shared only)
  // CAL: measured mechanical calibration per tactic (multiplies damage) so every order starts even before the design modifiers. Generated by cbuild/calibrate.js.
  const CAL = {alpha_strike: 0.83, bastion_advance: 1.39, boarding: 1.26, broadside: 1.68, close_assault: 0.73, coordinated: 0.68, disciplined: 1.12, evasive: 0.9, flagship_hunt: 1.35, flanking: 1.5, fortress: 3.5, hail: 1.85, harmonics: 0.72, hit_and_run: 1.38, hold_fire: 1.26, iron_charge: 0.5, jamming: 0.83, lightning_raid: 1.3, pick_off: 1.0, ramming: 0.78, screen_damaged: 1.22, shadow_flank: 2.78, standoff: 1.09, strafing: 1.43, torpedo_barrage: 0.7, vanish: 1.27};
  for (const k in CAL) if (TACTICS[k]) TACTICS[k].cal = CAL[k];
  // Per-faction calibration (weapon arcs differ by faction: a circling broadside suits Bastion ships but not Foundry's forward batteries). Generated by cbuild/calibrate_fac.js.
  const CALF = {spy: {alpha_strike: 0.73, broadside: 1.85, close_assault: 0.63, evasive: 0.53, flagship_hunt: 1.41, flanking: 0.98, hold_fire: 1.02, pick_off: 0.74, screen_damaged: 1.2, shadow_flank: 1.85, standoff: 1.2, strafing: 1.12, torpedo_barrage: 0.62, vanish: 0.9}, atk: {alpha_strike: 0.52, boarding: 1.06, broadside: 2.25, close_assault: 0.46, evasive: 0.67, flagship_hunt: 0.89, flanking: 1.23, hold_fire: 1.2, iron_charge: 0.58, pick_off: 0.71, ramming: 0.74, screen_damaged: 1.26, standoff: 1.65, strafing: 1.38, torpedo_barrage: 0.57}, cr: {alpha_strike: 1.1, broadside: 1.79, close_assault: 0.97, evasive: 1.19, flagship_hunt: 1.88, flanking: 1.15, hit_and_run: 1.19, hold_fire: 1.15, jamming: 1.02, lightning_raid: 1.22, pick_off: 0.84, screen_damaged: 1.09, standoff: 1.37, strafing: 1.14, torpedo_barrage: 0.62}, dip: {alpha_strike: 0.82, broadside: 1.49, close_assault: 0.73, coordinated: 0.62, evasive: 0.85, flagship_hunt: 1.88, flanking: 0.98, harmonics: 0.57, hold_fire: 0.99, pick_off: 0.93, screen_damaged: 1.18, standoff: 1.17, strafing: 1.28, torpedo_barrage: 0.55}, ord: {alpha_strike: 0.95, bastion_advance: 1.39, broadside: 1.0, close_assault: 1.13, disciplined: 0.94, evasive: 0.94, flagship_hunt: 1.53, flanking: 0.95, fortress: 2.78, hold_fire: 2.1, pick_off: 0.93, screen_damaged: 1.09, standoff: 1.63, strafing: 1.61, torpedo_barrage: 0.7}};
  function liveShips(side) { return side.ships.filter(s => s.alive && s.status === 'active'); }
  function tacticUsable(b, side, id) {
    const t = TACTICS[id]; if (!t || !t.tier) return false;
    if (t.fac && t.fac !== side.faction) return false;
    const L = liveShips(side); if (!L.length) return false;
    if (t.needs === 'guided' && !L.some(s => s.hps.some(h => h.w.delivery === 'guided'))) return false;
    if (t.needs === 'cloakable' && (b.env.cloakAllowed === false || !L.some(s => s.canCloak && !s.cloaked && !s.cloakAt))) return false;
    if (t.needs === 'cloaked' && !L.some(s => s.cloaked)) return false;
    if (id === 'flagship_hunt') { const foe = b.sides[otherSide(b, side.id)]; if (!foe || !foe.flagship || !foe.flagship.alive) return false; }
    if (id === 'screen_damaged' && !L.some(s => hullFrac(s) < .6)) return false;
    return true;
  }
  function otherSide(b, id) { return Object.keys(b.sides).find(k => k !== id); }
  function offerTactics(b, sideId) {   // one random tactic per tier from the generic pool plus this race's own; race and cloak options weigh more
    const side = b.sides[sideId], out = [];
    if (!b.trnd) b.trnd = rng((b.seed * 7 + 13) >>> 0);
    for (const tier of [3, 2, 1]) {
      const pool = Object.keys(TACTICS).filter(id => TACTICS[id].tier === tier && tacticUsable(b, side, id));
      if (!pool.length) continue;
      const w = pool.map(id => TACTICS[id].fac ? 1.6 : TACTICS[id].cloak ? 2 : 1), tot = w.reduce((a, x) => a + x, 0);
      let r = b.trnd() * tot, k = 0; while (k < pool.length - 1 && (r -= w[k]) > 0) k++;
      out.push(pool[k]);
    }
    return out;
  }
  function setTactic(b, sideId, id) {
    const side = b.sides[sideId], t = TACTICS[id]; if (!t) return;
    side.tac = id; side.tacHist.push(id); side.tacTurn = b.turn || 0; b.stats.ordersUsed['tactic:' + id] = (b.stats.ordersUsed['tactic:' + id] || 0) + 1;
    if (id === 'surrender') { side.surrendered = true; return; }
    if (id === 'flee') side.fleeing = true;
    side.focus = null;
    if (t.form) side.formation = t.form;
    for (const s of liveShips(side)) {
      let ord = t.order;
      if (t.cloak === 'engage' && s.canCloak && !s.cloaked) { s.cloakAt = b.t + 4; s.shield = s.shield.map(() => 0); event(b, { k: 'cloaking', s: s.id }); }
      else if (s.cloaked && (t.cloak === 'ambush' || (s.state && s.state.ambushing))) { ord = 'charge'; s._amb = true; }   // an ambush in progress carries on until it strikes
      else if (s.cloaked && id !== 'flee') ord = 'hold_position';   // cloaked ships stay hidden and wait for an ambush order
      if (t.repair && hullFrac(s) < .6) ord = 'repair';
      if (t.shieldBoost) for (let i = 0; i < 6; i++) s.shield[i] = Math.min(s.maxShield[i], s.shield[i] + s.maxShield[i] * t.shieldBoost);
      s.order = ord; s.tspec = t.target || 'nearest'; s.target = null; s.state = { engaged: true, ambushing: !!s._amb }; s._amb = false; s.power = t.power || 'balanced';
    }
  }
  function resolveTurn(b) {   // call once both sides have set a tactic: works out this turn's modifiers from the hidden wheel
    const ids = Object.keys(b.sides);
    for (const id of ids) {
      const me = b.sides[id], op = b.sides[otherSide(b, id)], t = TACTICS[me.tac] || {}, o = TACTICS[op && op.tac] || {};
      const m = { dmg: (t.dmg || 1) * calOf(me.faction, me.tac), taken: t.taken || 1, acc: t.acc || 1, accIn: t.accIn || 1, guided: t.guided || 1 };
      const still = x => x.order === 'hold_position' || x.order === 'hail';
      if (still(t) && !still(o) && o.cls !== 'F') m.dmg *= .6;   // calibration: a fleet sitting still keeps every gun on an approaching enemy; this offsets the engine's arc advantage (see report)
      if (BEATS[t.cls] === o.cls) m.dmg *= WHEEL.adv;         // our approach catches theirs out
      if (BEATS[o.cls] === t.cls) m.dmg *= WHEEL.dis;         // theirs catches ours out
      if (o.cls === 'D' && t.tier === 3) { m.dmg *= .9; m.taken *= 1.15; }   // an all-out attack into a prepared defence
      const TB = { 3: 2, 2: 1, 1: 3 };   // tier wheel: top overpowers mid, mid wears down low, low weathers top
      if (TB[t.tier] === o.tier) m.dmg *= 1.1; else if (TB[o.tier] === t.tier) m.dmg *= .95;
      if (t.cls === 'F' && o.tier === 3 && o.cls !== 'R') m.taken *= 1.1;
      m.dmg *= 1 + clamp(gauss(b.trnd || b.rnd) * .05, -.12, .12);   // fortunes of the turn
      me.mods = m;
    }
    const [a, c] = ids.map(i => b.sides[i]);
    if (a && c) {
      const tA = TACTICS[a.tac] || {}, tC = TACTICS[c.tac] || {};
      const accept = (h, other) => h.hail && (other.hail || other.tier === 1);
      if (accept(tA, tC) || accept(tC, tA)) { b.over = true; b.winner = 'draw'; b.reason = 'ceasefire agreed'; }
    }
    const dealt = b.ships.reduce((x, sh) => x + sh.dmgDealt, 0);
    b.quietTurns = b.turn && dealt - (b.lastDealt || 0) < .01 ? (b.quietTurns || 0) + 1 : 0; b.lastDealt = dealt;
    if (b.quietTurns >= 3 && !b.over) { b.over = true; b.winner = 'draw'; b.reason = 'both fleets disengaged'; }
    b.turn = (b.turn || 0) + 1; b.turnEnds = b.t + TURN_SEC;
  }
  function aiTactic(b, sideId, offered) {   // a commander's choice: weighed by the odds, and sometimes reading the enemy's habits
    const side = b.sides[sideId], foe = b.sides[otherSide(b, sideId)];
    const my = liveShips(side).reduce((a, s) => a + strength(s), 0), th = foe ? liveShips(foe).reduce((a, s) => a + strength(s), 0) : 0;
    const r = my / Math.max(1e-6, th), never = NEVER_RETREAT[side.faction], R = b.trnd || b.rnd;
    if (!never && r < .2 && R() < .6) return 'flee';
    if (!never && r < .1 && R() < .3) return 'surrender';
    if (!never && r < .6 && R() < (side.faction === 'dip' ? .2 : .08)) return 'hail';   // the weaker side sometimes opens hailing frequencies (Benjinas more readily)
    const H = foe ? foe.tacHist : [], last = foe && foe.tacTurn === (b.turn || 0) ? H[H.length - 2] : H[H.length - 1], lc = last && TACTICS[last] && TACTICS[last].cls;   // never peek at a choice made this turn
    if (lc && R() < .35) { const c = offered.find(id => BEATS[TACTICS[id].cls] === lc); if (c) return c; }   // expects them to repeat themselves
    const sat = last && ['hold_position', 'hail'].includes(TACTICS[last].order);
    const w = offered.map(id => { const t = TACTICS[id]; if (sat && ['hold_position', 'hail', 'standoff', 'screen'].includes(t.order)) return .15; return t.tier === 3 ? (r > 1.2 ? 3 : 1.4) : t.tier === 2 ? 2 : (r < .8 ? 2.6 : 1); });
    let x = R() * w.reduce((a, v) => a + v, 0), k = 0; while (k < offered.length - 1 && (x -= w[k]) > 0) k++;
    return offered[k];
  }

  function calOf(fac, id) { const g = (TACTICS[id] || {}).cal || 1, v = (CALF[fac] || {})[id]; return v != null ? g * Math.pow(v / g, CALFRAC) : g; }   // partial calibration: CALFRAC of the way from the shared value to the faction's own
  const setWheel = (a, d) => { WHEEL.adv = a; WHEEL.dis = d; }, setCalFrac = f => { CALFRAC = f; };
  const API = { create, step, run, summary, hullFrac, calOf, setWheel, setCalFrac, WHEEL, TACTICS, TURN_SEC, offerTactics, setTactic, resolveTurn, aiTactic, tacticUsable, ORDERS, FORMS, SECT, ROUND, hullFrac, maxRange, optRange, version: '1.0' };
  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  root.SFCE = API;
})(typeof window !== 'undefined' ? window : globalThis);
