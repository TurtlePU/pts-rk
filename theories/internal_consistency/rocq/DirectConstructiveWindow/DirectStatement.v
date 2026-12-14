From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From Interpretation_of_R Require DirectRCommonCodes DirectRStructural.
From DirectWitness Require Observation.
From DirectWindow Require Query Observer Public.
From DirectWindowSource Require Export Witness.
From DirectConstructiveWindow Require Search Endpoint.
Local Abbreviation arr := DirectRCommonCodes.CommonCodes.Arrow.
Local Abbreviation bot := DirectRCommonCodes.CommonCodes.Bottom.

Definition positive : @typ nat RankSorts 0 ε Export.t Export.K := Export.typed.
Definition actual_search p w : {L|Observer.verify (Ports.ledger Export.dictionary Export.rules)
 Observation.Published.A p w L=true}.
Proof.
 destruct(Endpoint.ranges p w)as [L ok];exists L.
 exact(Rectangle.member _ _ _ p w p w L (le_n _) (le_n _) ok).
Defined.
Definition contradiction p w (yes:Observation.accepts Observation.Published.A p w=true) :
 {u:Term nat 0 | @typ nat RankSorts 0 ε u (arr Export.K bot) /\
   @typ nat RankSorts 0 ε (app u Export.t) bot}.
Proof.
 exists(proj1_sig(Endpoint.refuter p w yes));split;[apply(proj2_sig(Endpoint.refuter p w yes))|apply Endpoint.application].
Defined.
Print Assumptions positive.
Print Assumptions actual_search.
Print Assumptions contradiction.

From Stdlib Require Import Lists.List Bool.Bool.
From DirectWindow Require Import Window Ladder Rule Ports.
Import E ListNotations.
(* All previous addresses survive the append. Only the extra rule claims
   falsity without a premise. No choice of bounds can repair this change. *)
Example corrupt_row names ws q p w L :
 Observer.verify (ledger(names++[([],Bot)]) (([],length names)::ws)) q p w L=false.
Proof.
 destruct L as [|r [|s tail]];[reflexivity|reflexivity|].
 assert(row:eval(r::s::tail) Observer.zero_env (spec (names++[([],Bot)]) ([],length names))=false).
 { unfold spec,clause;cbn [fst snd map fold_right];unfold label;rewrite nth_middle;reflexivity. }
 assert(bill:eval(r::s::tail) Observer.zero_env (ledger(names++[([],Bot)]) (([],length names)::ws))=false).
 { change (andb (eval (r::s::tail) Observer.zero_env (spec (names++[([],Bot)]) ([],length names)))
    (eval (r::s::tail) Observer.zero_env (ledger(names++[([],Bot)]) ws))=false).
   now rewrite row. }
 unfold Observer.verify;rewrite bill;repeat rewrite Bool.andb_false_r;reflexivity.
Qed.
Print Assumptions corrupt_row.
