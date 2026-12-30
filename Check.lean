/-
`formal/diff … | check`: every line is something the real program did; each is done again by the Lean definitions the
theorems are about, and must come out the same. Exits 1 on the first difference.
-/
import Lasthand
open Lasthand

def rateOf (t : Int) : Rates := (tiers[t.toNat]?).getD ⟨0, 0⟩

def showFees (f : Fees) : List Int := [f.total, f.platform, f.keeper, f.creator, f.pot]
def optOut {α : Type} (o : Option α) (f : α → List Int) : List Int :=
  match o with
  | none => [0]
  | some a => 1 :: f a

def bucketsOf : List Int → Option (Buckets × List Int)
  | rt :: rc :: rs :: rn :: at_ :: ac :: as_ :: an :: pt :: pc :: ps :: rest =>
    some (⟨⟨rt.toNat, rc.toNat, rs, rn⟩, ⟨at_.toNat, ac.toNat, as_, an⟩, ⟨pt.toNat, pc.toNat, ps, 0⟩⟩, rest)
  | _ => none
def showBuckets (b : Buckets) : List Int :=
  [b.recent.tokens, b.recent.cost, b.recent.since, b.recent.newest, b.aged.tokens, b.aged.cost, b.aged.since,
   b.aged.newest, b.patient.tokens, b.patient.cost, b.patient.since]
def showParts (ps : List Part) : List Int := ps.flatMap fun p => [(p.tokens : Int), (p.bps : Int)]

def partsOf : List Int → List Part
  | t :: b :: rest => ⟨t.toNat, b.toNat⟩ :: partsOf rest
  | _ => []

/-- One call of one function. -/
def mathLine (f : String) (a : List Int) : Option (List Int) :=
  let n (i : Nat) : Nat := (a.getD i 0).toNat
  match f with
  | "fees" => some (optOut (fees (n 0) (rateOf (n 1))) showFees)
  | "openfee" => some [openFeeBps (n 0)]
  | "buy" => some (optOut (quoteBuyAt (n 0) (n 1) (n 2) (n 3) (rateOf (n 4))) fun q =>
      [(q.tokensOut : Int), q.net] ++ showFees q.fees ++ [(q.openFee : Int)])
  | "sell" => some (optOut (quoteSellParts (n 0) (n 1) (n 2) (partsOf (a.drop 4)) (rateOf (n 3))) fun q =>
      [(q.gross : Int), q.solOut] ++ showFees q.fees)
  | "mark" => some [markFee (n 0 == 1) (n 1) (n 2)]
  | "hatchcost" => some [hatchCost (n 0)]
  | "settle" => some (optOut (settleHatch isqrt (n 0)) fun o => [(o.tokens : Int), o.solUsed, o.curveSol, o.pot])
  | "share" => let r := hatchShare (n 0) (n 1) (n 2) (n 3); some [1, r.1, r.2]
  | "vested" => some [vested (n 0) (n 1)]
  | "label" => some [holdLabel (a.getD 0 0)]
  | "addpot" => let c := addToPot ⟨n 0, n 1, n 2, n 3, []⟩ (n 4); some [c.pot, c.buyback, c.elig, c.rpt]
  | "forfeit" => some [forfeitShare (n 0) (n 1) (n 2)]
  | "refresh" => do
    let (b, r) ← bucketsOf a
    let bal := (r.getD 0 0).toNat
    let now := r.getD 1 0
    some (showBuckets (refresh b bal now) ++ [(trimTook b bal now : Int)])
  | "plan" => do
    let (b, r) ← bucketsOf a
    some (showParts ((planSell b (r.getD 0 0).toNat (r.getD 1 0).toNat (r.getD 2 0)).parts (rateOf (r.getD 3 0))))
  | "apply" => do
    let (b, r) ← bucketsOf a
    some (showBuckets (applySell b (planSell b (r.getD 0 0).toNat (r.getD 1 0).toNat (r.getD 2 0))))
  | "add" => do
    let (b, r) ← bucketsOf a
    some (showBuckets (addTokens b (r.getD 0 0).toNat (r.getD 1 0).toNat (r.getD 2 0) (r.getD 3 0)))
  | _ => none

/-- The whole state, as `diff` prints it. -/
def showWorld (w : World) : List Int :=
  let s := w.st
  [(s.lamports : Int), s.realSol, s.platform, s.keeper, s.creator, if s.creatorOut then 1 else 0, s.r.pot, s.r.buyback,
   s.r.elig, s.r.rpt, if s.settled then 1 else 0, s.hatchSol, s.hatchUsed, s.hatchTokens, s.solLeft, s.tokLeft,
   s.reserve, s.vault, s.circ, s.burned]
  ++ [(s.bids.length : Int)] ++ s.bids.flatMap (fun b => [(b.amount : Int), (b.claimed : Int)])
  ++ [(s.r.ps.length : Int)]
  ++ (w.bk.zip s.r.ps).flatMap fun (b, p) =>
    showBuckets b ++ (if b.patient.tokens = p.patient then [(p.debt : Int), (p.owed : Int)] else [-1, -1])

def opOf (o : String) (a : List Int) : Option Op :=
  let n (i : Nat) : Nat := (a.getD i 0).toNat
  let z (i : Nat) : Int := a.getD i 0
  match o with
  | "nothing" => some .nothing
  | "gift" => some (.gift (n 0))
  | "bid" => some (.bid (n 0))
  | "raise" => some (.raise (n 0) (n 1))
  | "settle" => some .settle
  | "claim" => some (.claim (n 0) (n 1) (n 2) (n 3) (z 4) (z 5))
  | "buy" => some (.buy (n 0) (n 1) (rateOf (z 2)) (n 3) (n 4) (z 5))
  | "sell" => some (.sell (n 0) (n 1) (rateOf (z 2)) (n 3) (z 4) (n 5) (n 6 == 1))
  | "collect" => some .collect
  | "creator" => some .creator
  | "rewards" => some (.rewards (n 0) (n 1) (z 2))
  | "sync" => some (.sync (n 0) (n 1 == 1) (n 2) (z 3))
  | "buyback" => some (.buyback (n 0))
  | _ => none

structure Tally where
  world : Option World := none
  guard : Option G := none
  people : Nat := 0
  cfg : Option Cfg := none
  rent : Nat := 0
  calls : Nat := 0
  steps : Nat := 0

def showGuard (g : G) (people : Nat) : List Int :=
  [(g.buys : Int), g.slot] ++ (List.range people).flatMap fun w =>
    let r := g.recs w; [(r.bought : Int), if r.counted then 1 else 0, if r.live then 1 else 0]

def showCfg (c : Cfg) (probes : List Int) : List Int :=
  [(c.pause : Int), c.pauseUntil, c.launchFee, c.markBps] ++ probes.flatMap fun t => [t, (c.pauseNow t : Int)]

/-- Every other pair of a probe list: its times. -/
def times : List Int → List Int
  | t :: _ :: rest => t :: times rest
  | _ => []

def optNat (i : Int) : Option Nat := if i < 0 then none else some i.toNat

/-- The program's answer and the model's must agree: both did it (and the model's state moves on), or both refused. -/
def agree {α : Type} (line : String) (ok : Int) (got : Option α) (keep : α) : Except String α :=
  match ok, got with
  | 1, some a => .ok a
  | 0, none => .ok keep
  | _, some _ => .error s!"the model does what the program refused: {line}"
  | _, none => .error s!"the model refuses what the program did: {line}"

def words (l : String) : List String := (l.splitOn " ").filter (· ≠ "")
def ints (l : List String) : List Int := l.map fun s => (s.toInt?).getD (-7777777)

partial def loop (h : IO.FS.Stream) (acc : Tally) (last : String) : IO Tally := do
  let line ← h.getLine
  if line = "" then throw (IO.userError "stopped half way: no end")
  let ws := words (line.trimAscii.toString)
  match ws with
  | [] => loop h acc last
  | ["end"] => return acc
  | "op" :: o :: args =>
    match acc.world, opOf o (ints args) with
    | some w, some op =>
      match w.run op with
      | some w' => loop h { acc with world := some w' } line
      | none => throw (IO.userError s!"the model refuses what the program did: {line}")
    | _, _ => throw (IO.userError s!"unread: {line}")
  | "launch" :: rest =>
    -- no mint or freeze authority, only the metadata extensions, a keyless vault, the supply in it, none with the creator
    if ints rest = [1, 1, 1, 1, (SUPPLY : Int), St.launch.vault, St.launch.circ] then loop h { acc with steps := acc.steps + 1 } last
    else throw (IO.userError s!"a coin isn't launched keyless with its whole supply in the vault: {line}")
  | ["gstart", people, slot] =>
    loop h { acc with guard := some (G.start (ints [slot]).head!.toNat), people := (ints [people]).head!.toNat } line
  | "gbuy" :: args =>
    match acc.guard, ints args with
    | some g, [i, sol, tokens, since, slot, ok] =>
      match agree line ok (g.buy i.toNat sol.toNat tokens.toNat since.toNat slot.toNat) g with
      | .ok g' => loop h { acc with guard := some g' } line
      | .error e => throw (IO.userError e)
    | _, _ => throw (IO.userError s!"unread: {line}")
  | "gclose" :: args =>
    match acc.guard, ints args with
    | some g, [i, since, ok] =>
      match agree line ok (g.close i.toNat since.toNat) g with
      | .ok g' => loop h { acc with guard := some g' } line
      | .error e => throw (IO.userError e)
    | _, _ => throw (IO.userError s!"unread: {line}")
  | "gstate" :: rest =>
    match acc.guard with
    | some g =>
      let got := showGuard g acc.people
      if got = ints rest then loop h { acc with steps := acc.steps + 1 } last
      else throw (IO.userError s!"differs after {last}program {ints rest}\nmodel   {got}")
    | none => throw (IO.userError s!"unread: {line}")
  | ["pstart", rent, fee, now] =>
    let r := (ints [rent]).head!.toNat
    match Cfg.init r (ints [fee]).head!.toNat (ints [now]).head! with
    | some c => loop h { acc with cfg := some c, rent := r } line
    | none => throw (IO.userError s!"the model refuses the config the program made: {line}")
  | "pupd" :: args =>
    match acc.cfg, ints args with
    | some c, [now, fee, pause, mark, other, ok] =>
      match agree line ok (c.update acc.rent now ⟨optNat fee, optNat pause, optNat mark, other == 1⟩) c with
      | .ok c' => loop h { acc with cfg := some c' } line
      | .error e => throw (IO.userError e)
    | _, _ => throw (IO.userError s!"unread: {line}")
  | "pstate" :: rest =>
    match acc.cfg with
    | some c =>
      let want := ints rest
      let got := showCfg c (times (want.drop 4))
      if got = want then loop h { acc with steps := acc.steps + 1 } last
      else throw (IO.userError s!"differs after {last}program {want}\nmodel   {got}")
    | none => throw (IO.userError s!"unread: {line}")
  | "state" :: rest =>
    let want := ints rest
    match acc.world with
    | some w =>
      let got := showWorld w
      if got = want then loop h { acc with steps := acc.steps + 1 } last
      else throw (IO.userError s!"differs after {last}program {want}\nmodel   {got}")
    | none =>
      let people := (want.getD 21 0).toNat
      let w : World :=
        ⟨{ St.launch with r := { St.launch.r with ps := List.replicate people ⟨0, 0, 0⟩ } }, List.replicate people {}⟩
      if showWorld w = want then loop h { acc with world := some w, steps := acc.steps + 1 } last
      else throw (IO.userError s!"a coin doesn't start as launched: {line}")
  | f :: rest =>
    let args := rest.takeWhile (· ≠ "=")
    let want := ints (rest.drop (args.length + 1))
    match mathLine f (ints args) with
    | some got =>
      if got = want then loop h { acc with calls := acc.calls + 1 } last
      else throw (IO.userError s!"differs: {line}model {got}")
    | none => throw (IO.userError s!"unread: {line}")

def main : IO UInt32 := do
  try
    let acc ← loop (← IO.getStdin) {} ""
    IO.println s!"{acc.calls} calls and {acc.steps} states: the same"
    return if acc.calls + acc.steps = 0 then 1 else 0
  catch e =>
    IO.eprintln e.toString
    return 1
