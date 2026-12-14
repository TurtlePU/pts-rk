(** The literal successor-closed branch satisfies all nine relational Q-minus
    axioms.  Every quantified variable ranges over Selector.good. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Selector.
From UniformTarget Require Import Cut Partial.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation v1 := (variable (fsucc fzero)).
Local Abbreviation v2 := (variable (fsucc (fsucc fzero))).
Local Abbreviation v3 := (variable (fsucc (fsucc (fsucc fzero)))).
Definition all_good {n} (body : formula (S n)) := universal (implication (good v0) body).
Definition g1 : formula 0 := all_good (all_good (implication (equal (successor v1) (successor v0)) (equal v1 v0))).
Definition g2 : formula 0 := all_good (neg (equal zero (successor v0))).
Definition g3 : formula 0 := all_good (disjunction (equal v0 zero) (predecessor v0)).
Definition functional (op : term 4 -> term 4 -> term 4) : formula 0 :=
  all_good (all_good (all_good (all_good (implication (conjunction (graph op v3 v2 v1) (graph op v3 v2 v0)) (equal v1 v0))))).
Definition g5 : formula 0 := all_good (graph addition v0 zero v0).
Definition g6 : formula 0 := all_good (all_good (all_good (implication (graph addition v2 v1 v0)
  (graph addition v2 (successor v1) (successor v0))))).
Definition g8 : formula 0 := all_good (graph multiplication v0 zero zero).
Definition g9 : formula 0 := all_good (all_good (all_good (all_good (implication
  (conjunction (graph multiplication v3 v2 v1) (graph addition v1 v3 v0)) (graph multiplication v3 (successor v2) v0))))).
Definition axioms := [g1;g2;g3;functional addition;g5;g6;functional multiplication;g8;g9].
Lemma closure_ren {n m} (f:Fin n -> Fin m) : frename f closure = closure.
Proof. unfold closure. change ((universal (implication (frename (weak f) (good v0))
  (frename (weak f) (good (successor v0))))) = @closure m). now rewrite !rename_good. Qed.
Local Opaque good graph closure.
Local Ltac open_domains := repeat (apply universal_intro, implication_intro; cbn [map];
  change closed_branch with (@closure 0) in *; rewrite ?closure_ren, ?rename_good; cbn [trename]).
Local Ltac advance_slot k := lazymatch k with O => left; reflexivity | S ?p => right; advance_slot p end.
Local Ltac at_slot k := apply hypothesis; advance_slot k.
Lemma functionality op : derives [closed_branch] (functional op).
Proof. unfold functional. open_domains. apply implication_intro. eapply single;
  [eapply conjunction_left|eapply conjunction_right]; apply here_rule. Qed.
Theorem interpreted a : In a axioms -> derives [] (implication closed_branch a).
Proof.
  cbn [axioms In]. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|bad]]]]]]]]];
    try contradiction; apply implication_intro; try apply functionality.
  - unfold g1; open_domains. apply (Partial.injective _ v1 v0); [at_slot 1|at_slot 0].
  - unfold g2; open_domains. apply implication_intro.
    eapply implication_elim; [apply (Partial.nonzero _ v0); at_slot 1|apply eq_sym_rule,here_rule].
  - unfold g3; open_domains. apply Partial.pred; at_slot 0.
  - unfold g5; open_domains. apply add_zero; at_slot 0.
  - unfold g6; open_domains. apply implication_intro,add_next; [at_slot 4|apply here_rule].
  - unfold g8; open_domains. apply mul_zero; at_slot 0.
  - unfold g9; open_domains. apply implication_intro. eapply (mul_next _ v3 v2 v1 v0); [at_slot 5|eapply conjunction_left;apply here_rule|eapply conjunction_right;apply here_rule].
Qed.
Print Assumptions interpreted.
