(** Finite course-of-values induction. Abstract the row types in the motive.
    A prefix stores the truth of progress and of all the rows already seen.
    A final step may select the last row, including a false row. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Retained.
Import ListNotations Core CommonCodes Structural FiniteTables.
Local Abbreviation v := NVar.
Definition truth (b:bool) : Term nat 0 := if b then Top else Bottom.
Definition bit b := NClosed (truth b).
Definition progress h row := implb h row.

Inductive rule := append (last good history row:bool) | weaken (history:bool).
Definition bits := [false;true].
Definition rules := flat_map (fun last=>flat_map (fun g=>flat_map (fun h=>
 map (append last g h) bits) bits) bits) bits ++ map weaken bits.
Definition bitno (b:bool) := if b then 1 else 0.
Definition tag k := match k with
 | append last g h row=>10+8*bitno last+4*bitno g+2*bitno h+bitno row
 | weaken h=>26+bitno h end.
Definition before k := match k with append _ g h _=>(g,h)|weaken h=>(true,h) end.
Definition after k := match k with
 | append last g h row=>(g && progress h row,if last then row else h && row)%bool
 | weaken h=>(false,h) end.
Definition at_pair (P:named) (s:bool*bool) := napps P [bit(fst s);bit(snd s)].
Definition methods := [(1,nArrow (NSort 1) (nArrow (NSort 1) (NSort 2)));
 (2,at_pair(v 1)(true,true))]++map(fun k=>(tag k,nArrow(at_pair(v 1)(before k))(at_pair(v 1)(after k))))rules.
Definition inputs := map (fun f=>v(fst f)) methods.
Definition relation := close (nlams [(30,NSort 1);(31,NSort 1)]
 (npis methods (napps(v 1)[v 30;v 31]))) eq_refl.
Definition at_ (s:bool*bool) := app(app relation (truth(fst s)))(truth(snd s)).
Definition start := close(nlams methods(v 2))eq_refl.
Definition lift_rule k := close(nlams((40,at_pair(NClosed relation)(before k))::methods)
 (NApp(v(tag k))(napps(v 40)inputs)))
 (ltac:(destruct k as [[][][][]|[]];reflexivity)).
Lemma start_typed : Typed ε start (at_(true,true)).
Proof. Retained.check_term. Qed.
Lemma lift_typed k : Typed ε (lift_rule k) (Arrow(at_(before k))(at_(after k))).
Proof. destruct k as [[][][][]|[]];Retained.check_term. Qed.

Definition motive := nlams [(30,NSort 1);(31,NSort 1)] (nArrow(v 30)(v 31)).
Definition arrowbit (s:bool*bool) := nArrow(bit(fst s))(bit(snd s)).
Definition method k := let src:=before k in let dst:=after k in
 nlams [(40,arrowbit src);(41,bit(fst dst))]
 (if snd dst then NClosed top_proof else
  if fst dst then NApp(v 40)(NClosed top_proof) else v 41).
Definition fields := [(30,NSort 1);(31,NSort 1);(32,napps(NClosed relation)[v 30;v 31])].
Definition program := close(nlams fields(napps(v 32)
 (motive::NLam 40 (bit true)(v 40)::map method rules)))eq_refl.
Definition classifier := close(npis fields(nArrow(v 30)(v 31)))eq_refl.
Theorem deduction : Typed ε program classifier.
Proof. Retained.check_term. Qed.
Definition run g h c := app(app(app program (truth g))(truth h))c.
Lemma run_typed g h c (ok:Typed ε c (at_(g,h))) :
 Typed ε (run g h c) (Arrow(truth g)(truth h)).
Proof.
 unfold run;eapply arrow_application;[|exact ok];destruct g,h;Retained.check_term.
Qed.
Definition certified s := {t:Term nat 0 | Typed ε t (at_ s)}.
Definition advance k (src:certified(before k)) : certified(after k) :=
 exist _ (app(lift_rule k)(proj1_sig src)) (arrow_application _ _ _ _ _ (lift_typed k)(proj2_sig src)).
Print Assumptions deduction.
Print Assumptions lift_typed.
Print Assumptions run_typed.
