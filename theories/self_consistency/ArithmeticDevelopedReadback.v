(** The residual of a successful read may erase weak contractions. Its
    certificate is bounded by the original script. All residuals use one
    syntax observer and one normalized destination for both reading modes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackFunctionSyntax ArithmeticRelativeModelCarrier ArithmeticStructuralCallBounds
 ArithmeticFusedSymbolicHeadStore ArithmeticSuperdevelopmentBinder ArithmeticReadbackConstructors
 ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation
 ArithmeticCallSyntax ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticClauseRenaming ArithmeticClauseFormula
 ArithmeticGroundHornSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticDevelopedReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs := (nat -> term).
Local Abbreviation rn := rename_term. Local Abbreviation st := subst_term.
Local Abbreviation ren := ArithmeticParallelPassObservation.ren.
Local Abbreviation sub := ArithmeticParallelPassObservation.sub.
Local Abbreviation op := ArithmeticReadbackFunctionSyntax.op.
Local Abbreviation fact := ArithmeticNormalizedFacts.fact.
Local Abbreviation mod W R := (ArithmeticCheckerFacts.model W R (Succ W)).
Local Abbreviation norm N T W R := (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)).
Local Abbreviation fit := ArithmeticFusedSymbolicHeadStore.ready.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.

Definition input (p:fs) b n t d u := fact (p 9) (Succ (p 8)) (op b) [n;t;d;u].
Definition output (p:fs) b n y d u := fact (p 13) (Succ (p 12)) (op b) [n;y;d;u].
Definition edge (p:fs) n t y := ArithmeticSuperdevelopmentBinder.observed (p 0) (p 4) n t y.
Definition bound (p:fs) := Add (p 8) (p 0).
Definition query_at b x := ArithmeticNormalizedProgram.query (op b) [x;x;x;x].
Definition result (p:fs) b n y d u :=
 BEx d (output (ren S p) b (shift_term n) (shift_term y) (Var 0) (shift_term u)).
Record models G (p:fs) := Models {
  store : derives G (fit (Add (p 8) (p 8)) p);
  source_raw : derives G (mod (p 6) (p 7));
  source_normal : derives G (norm (p 8) (p 9) (p 6) (p 7));
  target_raw : derives G (mod (p 10) (p 11));
  target_normal : derives G (norm (p 12) (p 13) (p 10) (p 11));
  source_width : derives G (Le (p 6) (p 10));
  source_range : derives G (Le (p 8) (p 12));
  residual_width : derives G (Le (p 1) (p 10));
  residual_range : derives G (Le (p 2) (p 12));
  query_room : forall b, derives G (Le (query_at b (bound p)) (p 12))
}.
Arguments store {G p} _. Arguments source_raw {G p} _. Arguments source_normal {G p} _.
Arguments target_raw {G p} _. Arguments target_normal {G p} _. Arguments query_room {G p} _ _.
Lemma input_ren p b n t d u f : rename_formula f (input p b n t d u) =
 input (ren f p) b (rn f n) (rn f t) (rn f d) (rn f u).
Proof. unfold input; rewrite ArithmeticNormalizedFacts.fact_rename; reflexivity. Qed.
Lemma output_ren p b n y d u f : rename_formula f (output p b n y d u) =
 output (ren f p) b (rn f n) (rn f y) (rn f d) (rn f u).
Proof. unfold output; rewrite ArithmeticNormalizedFacts.fact_rename; reflexivity. Qed.
Lemma result_ren p b n y d u f : rename_formula f (result p b n y d u) =
 result (ren f p) b (rn f n) (rn f y) (rn f d) (rn f u).
Proof. unfold result,BEx; cbn [rename_formula rename_term lift_rename]; rewrite output_ren.
 unfold output,ren; cbn [rename_term lift_rename]; rewrite !ArithmeticFormulaActions.rename_shift; reflexivity. Qed.
Lemma result_sub p b n y d u f : subst_formula f (result p b n y d u) =
 result (sub f p) b (st f n) (st f y) (st f d) (st f u).
Proof. unfold result,BEx,output; cbn [subst_formula subst_term lift_subst]; unfold ArithmeticNormalizedFacts.fact; rewrite ArithmeticCheckerFacts.fact_subst.
 unfold ren,sub; cbn [map subst_term lift_subst]; rewrite !ArithmeticDigitSubstitution.lift_shift; reflexivity. Qed.
Definition move_models G p J f (m:mv G J f) (M:models G p) : models J (ren f p).
Proof.
 destruct M as [s r a u v w x z j cap]; constructor.
 - pose proof (m _ s) as h; rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in h; exact h.
 - pose proof (m _ r) as h; rewrite ArithmeticCheckerFacts.model_rename in h; exact h.
 - pose proof (m _ a) as h; rewrite ArithmeticNormalizedFacts.model_rename in h; exact h.
 - pose proof (m _ u) as h; rewrite ArithmeticCheckerFacts.model_rename in h; exact h.
 - pose proof (m _ v) as h; rewrite ArithmeticNormalizedFacts.model_rename in h; exact h.
 - exact (m _ w).
 - exact (m _ x).
 - exact (m _ z).
 - exact (m _ j).
 - intro b; pose proof (m _ (cap b)) as h; cbn [rename_formula] in h.
   unfold query_at,ArithmeticNormalizedProgram.query in h; rewrite ArithmeticCallSyntax.invoke_rename in h; exact h.
Defined.
Definition pack G p b n y d u c (fee:derives G (Le c d)) (read:derives G (output p b n y c u)) :
 derives G (result p b n y d u).
Proof.
 apply (ex_intro _ _ c); unfold inst,output,ren; cbn [subst_formula subst_term replace_zero].
 unfold ArithmeticNormalizedFacts.fact; rewrite ArithmeticCheckerFacts.fact_subst; cbn [map subst_term replace_zero].
 rewrite !instantiate_shift_term; apply and_intro; assumption.
Defined.
Definition open_result G p b n y d u Z (got:derives G (result p b n y d u))
 (go:forall J f c,mv G J f -> derives J (Le c (rn f d)) ->
   derives J (output (ren f p) b (rn f n) (rn f y) c (rn f u)) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 eapply ex_elim;[exact got|]; match goal with |-derives (?F::?J) _ =>
 pose (m:=ArithmeticSourceModelWitnesses.under_binder G F); pose (h:=here J F) end.
 exact (go _ S (Var 0) m (and_left _ _ _ h) (and_right _ _ _ h)).
Defined.
Definition unchanged G p b n t d u (M:models G p) (read:derives G (input p b n t d u)):
 derives G (result p b n t d u).
Proof.
 apply (pack G p b n t d u d (reflexive G d)).
 exact (ArithmeticRelativeModelCarrier.two_model_fact G (p 8)(p 12)(p 6)(p 10)(p 7)(p 11)(p 9)(p 13) (op b) [n;t;d;u]
  (source_range _ _ M)(source_width _ _ M)(source_raw M)(target_raw M)(source_normal M)(target_normal M)read).
Defined.
Definition room G p b n y c u (M:models G p)
 (N:derives G (Le n (bound p))) (Y:derives G (Le y (bound p)))
 (C:derives G (Le c (bound p))) (U:derives G (Le u (bound p))) :
 derives G (Le (ArithmeticNormalizedProgram.query (op b) [n;y;c;u]) (p 12)).
Proof.
 eapply transitive;[|exact (query_room M b)].
 repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
End ArithmeticDevelopedReadback.
Print Assumptions ArithmeticDevelopedReadback.unchanged.
