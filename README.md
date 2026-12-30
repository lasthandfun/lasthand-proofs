# Formal proofs of the money

Lean 4 proofs about the [lasthand.fun](https://lasthand.fun) program's maths and about the whole money ledger of a
coin. Needs only Lean (the version in `lean-toolchain`), no Mathlib:

    lake build && ./axioms.sh

## What is proven
For any number of instructions, in any order, by anyone (`Lasthand/Ledger.lean`, `inv_reachable`):

| | |
|---|---|
| `always_solvent` | The coin account holds every lamport it owes: the curve's SOL, all fees, the pot, every refund. |
| `every_sell_covered` | Every token in anyone's wallet can be sold. The virtual 130 SOL is never paid out. |
| `every_claim_covered` | All holders' rewards, booked or not, are in the pot beside the buyback's share. |
| `every_bidder_covered` | Every refund and every Hatch token still due is there, whoever claims first. |
| `refund_in_full`, `send_all` | No refund is cut short; ten minutes after the settle a claim sends everything. |
| `k_never_falls` | x·y never drops below what the curve opened with. |
| `always_settles` | A Hatch can always be settled, for any bids. |

About the curve alone (`Curve.lean`): `no_free_sol`, `no_free_tokens` (no path of trades, of any length, takes SOL or
tokens for nothing), `round_trip`, `buyOut_lt` (a buy can't empty the reserve), `buyback_price` (a chunk moves the price
by at most 0.5%).

About fees (`Fees.lean`): they add up to the lamport; a buy pays at most 4.4%, and 10% more in the first 30 s
(`buy_fee_cap`); a sell at most 5.2%, or 7.2% with a mark (`sell_fee_range`, `sell_total_cap`), plus rounding; no mix of
buckets makes an honest sell fail (`honest_sell_quoted`).

About positions (`Positions.lean`): no token earns before it has been held 24 h, however and by whomever positions are
rolled (`refresh_old`, `addTokens_old`, `applySell_old`); a touched position never holds more than its wallet
(`refresh_tokens`, `sold_le_balance`).

About the Hatch's fairness (`Fair.lean`), for any number of bids, in any order:
- `hatch_one_rate`, `hatch_one_cost`: every bid gets ⌊b·Q/S⌋ tokens and spends ⌈b·U/S⌉: one price for all, rounding
  under one token and one lamport. `hatch_order_free`: the same bids in any order (any block, first second or last)
  give every bid the same. `hatch_mono`: a bigger bid never gets fewer tokens.
- `settle_price`: the Hatch never sells below the start price. `hatch_wallet_cap`: so no bid account gets more than 1.5%
  of the supply, in any state any history reaches (the ledger's bids now carry the program's `MIN_BID ≤ total ≤
  MAX_BID`, so the real program accepting a bid outside it fails the check). `maxBid_exact`: MAX_BID is 1.5% exactly.
- `no_mint`, `launch_creator_holds_nothing`: the vault, the wallets and the burned add up to at most the supply after
  any history, and at launch it's all in the vault, none with the creator.

About the launch guard (`Guard.lean`, trade.rs's guard, every buy and close in any order):
- `guard_cap`: no wallet buys more than 2% of the supply while the guard is on, however it splits its buys and whether
  or not it moves tokens out between them; `guard_refuses`: the buy that would pass it is refused.
- `guard_first_30s`, `guard_over_by_300s`, `guard_early_end`, `guard_stays_off`: on for at least 30 s, off by 300 s,
  off earlier only on its 20th counted buy, and never back on.
- `guard_wallets`: each counted buy is a different wallet's, so ending it early takes 20 wallets.

About the config authority (`Pause.lean`, update_config.rs and `pause_now`, any updates at any times):
- `full_pause_le_72h`: a full pause (no sells, claims or refunds) is never in force more than 72 h after it started.
- `full_pause_gap`: a new one starts only 24 h or more after the last moment one was in force.
- `pause_can_lift`: any pause can be lifted or lowered at any time. `fees_capped`: the launch fee stays ≤ 0.1 SOL and
  the mark fee ≤ 2%.

About each holder (`Holders.lean`): `hold_never_forfeits` (buying, selling, or a stranger's sync never costs a holder
whose tokens are in the wallet any reward), `move_out_forfeits`, `move_all_forfeits_all` (moving tokens out forfeits
that share of all unclaimed rewards, old ones too), `claim_first_keeps`, `round_trip_back` (the curve returns a buy less
at most 1 lamport), and worked numbers for a holder diluted until a sync and for unsellable dust.

About overflow (`Fits.lean`): every intermediate fits the type the Rust computes it in and every `as u64` is lossless.
A holder can't be locked out by the rewards maths (`settle_fits`, `reweigh_ok`).

No `sorry`, no axiom of ours, no `native_decide`, no `bv_decide`, no Mathlib: the proofs rest on Lean's kernel and its
three standard axioms (`axioms.sh` checks each theorem).

## What ties it to the program
The proofs are about Lean definitions, so they say nothing about a program those don't describe. A harness in the
program's repo runs the real thing and pipes every result into `check` (`Check.lean`), which does it again with the very
definitions the theorems are about. The program's CI runs it on every change:
- the real functions of math.rs, rewards.rs and positions.rs on 1.9 million random and edge inputs;
- the real `.so` on LiteSVM: random lives of coins (bids, settles, claims, buys, sells by marked wallets and by the
  creator, transfers, syncs, reward claims, buybacks, collects, donated SOL, days passing), every field of the coin, the
  bids and the positions compared after every instruction. `run_ok` proves each was one of the ledger's steps.

- the launch facts `St.launch` takes for granted, on every coin: no mint or freeze authority, no extension but the
  metadata pair (no transfer hook, no permanent delegate, no transfer fee), a vault with no delegate or close authority
  holding the whole supply, and none of it with the creator;
- the guard: a crowd of wallets buying every size (dust, the counting minimum, the exact edge of each wallet's room
  under the cap and one lamport past it), often in one slot, moving tokens out, closing records early and late; even
  seeds end the guard on its 20th counted buy, odd ones by time. Each buy and close, accepted or refused, and the
  guard state after it, through `Guard.lean`'s own functions;
- the pause: updates at every distance from the 72 h and 24 h edges, fees around their bounds, a bad level, empty
  updates; the config after each and the level in force at times around `pause_until`, through `Pause.lean`'s.

That is testing, not proof: it would miss a difference that only shows on inputs it never tried. It was made to fail:
planted in copies of the model, a guard ending a buy early, a cap 10,000 units off either way, a 24 h window a second
short, a 72 h pause a second long, a launch or mark fee cap one off, each failed the check; planted in the program, a
wallet counting twice, the guard's cap or the pause cooldown removed, an early lift not ending the pause, the Hatch's
MAX_BID check removed, each failed it too. A cap off by a single unit isn't seen: one lamport buys ~7,700 units.

## What is not proven
- The Rust itself, and the compilers: rustc, the sBPF back end. The link is the testing above.
- **Account checks**: signers, PDAs, owners, `has_one`, what Anchor generates. An attack on those isn't in the model:
  there, only holders sell their tokens and only the coin's own vault moves.
- Token-2022, the System program, the Solana runtime, and that `circ` is what wallets hold.
- The upgrade authority: an upgrade can replace everything proven here (a 2-of-3 multisig with a 24 h time lock on
  mainnet, note 45). Launch itself (Token-2022's mint and metadata calls; their outcome is tested, above), the open
  fee's time gate, slippage, rent.
- Per-wallet caps are per account: one person with many wallets gets 1.5% in the Hatch and 2% in the guard with each.
  The guard counts what a wallet buys, not what it holds, and not its Hatch tokens: a Hatch bidder can end the guard
  holding up to 1.5% + 2%, and after the guard there's no cap at all.
- The guard's slot rule (one counted buy per slot) is in the model and checked, but no theorem is about it.
- The Sense and reputation (they move no money).
- The integer square root: `always_settles` holds for any function; that Rust's is exact is only tested. Nor is it
  proven that the settle's loop never runs (a compute-unit claim).
- Times before 1970 or past the year 292 billion; `eligible` passing 2^64, which would need about 18,000 positions each
  with the whole supply held 24 h and none of them synced; more than 340 billion SOL of rewards on one coin.
- Anything off chain.

## When the program changes
Change the Lean here with it; the program's CI pins a commit of this repo and checks the program against it. If a proof
breaks, the change broke what it says, or the statement has to change: say which in the PR.
