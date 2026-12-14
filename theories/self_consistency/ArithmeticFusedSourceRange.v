(** The available support is a quantified argument of a bounded source-row
    induction. Its cost uses the original finite typing carrier and a bound
    on the number of retained binders in the original captured source. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticDigitBounds ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingRowDescent
  ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions ArithmeticFusedFutureFamilyInvariant
  ArithmeticTypedFamilyInvariant.
Module ArithmeticFusedSourceRange.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module F := ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Module R := ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module I := ArithmeticFusedFutureFamilyInvariant.ArithmeticFusedFutureFamilyInvariant.
Local Abbreviation rn := rename_term.
Local Abbreviation sb := subst_term.

Definition reserve e M j := Add e (Mul (Succ M) j).
Definition debit G e M j a (extent : derives G (Le a (Succ M))) :
  derives G (Le (reserve (Add a e) M j) (reserve e M (Succ j))).
Proof.
  pose (p:=Mul (Succ M) j). unfold reserve.
  eapply left_equality with (s:=Add e (Add p a)).
  - eapply ArithmeticEquality.transitivity;[apply addition;[apply eq_reflexivity|apply ArithmeticAdditionOrder.commutative]|].
    eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
    apply addition;[apply ArithmeticAdditionOrder.commutative|apply eq_reflexivity].
  - apply ArithmeticAdditionOrder.right_monotone.
    eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
    apply ArithmeticAdditionOrder.right_monotone,extent.
Defined.
Definition original_extent G O b a C t A (h : derives G (ArithmeticTypedEnvironmentSyntax.typing O (Add b a) C t A)) :
  derives G (Le a (Succ (normal_bound O))).
Proof.
  eapply transitive;[apply ArithmeticDigitBounds.extend_left|]. eapply successor_right,ArithmeticDiscreteOrder.reflects.
  exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Add b a;C;t;A] 0 h).
Defined.
Definition window P e := F.Family (F.origin P) (F.fixed P) (F.source_prefix P) (F.independent P)
  (F.base P) (F.logarithm P) (F.horizon P) (F.entry_size P) e (F.box P).
Definition demand P M limit j x e := Imp (Le (reserve e M j) limit) (I.at_code (window P e) x).
Definition support P M limit j x := alls 1 limit
  (demand (F.lift 1 P) (up 1 M) (up 1 limit) (up 1 j) (up 1 x) (Var 0)).
Definition row P M limit j x := Imp (R.result false (F.origin P) j x) (support P M limit j x).
Definition stage P M limit j := alls 1 (normal_bound (F.origin P))
  (row (F.lift 1 P) (up 1 M) (up 1 limit) (up 1 j) (Var 0)).
Definition level P M limit j := Imp (Le j (R.carrier (F.origin P))) (stage P M limit j).

Lemma demand_ren P M limit j x e f : rename_formula f (demand P M limit j x e) =
  demand (F.ren f P) (rn f M) (rn f limit) (rn f j) (rn f x) (rn f e).
Proof. unfold demand;cbn [rename_formula];rewrite I.at_code_rename;reflexivity. Qed.
Lemma demand_sub P M limit j x e f : subst_formula f (demand P M limit j x e) =
  demand (F.sub f P) (sb f M) (sb f limit) (sb f j) (sb f x) (sb f e).
Proof. unfold demand;cbn [subst_formula];rewrite I.at_code_subst;reflexivity. Qed.
Lemma support_ren P M b j x f : rename_formula f (support P M b j x) =
  support (F.ren f P) (rn f M) (rn f b) (rn f j) (rn f x).
Proof. unfold support;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,demand_ren,F.lift_ren,
  !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma support_sub P M b j x f : subst_formula f (support P M b j x) =
  support (F.sub f P) (sb f M) (sb f b) (sb f j) (sb f x).
Proof. unfold support;rewrite ArithmeticUniversalBlocks.block_subst,demand_sub,F.lift_sub,
  !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren P M b j x f : rename_formula f (row P M b j x) =
  row (F.ren f P) (rn f M) (rn f b) (rn f j) (rn f x).
Proof. unfold row;cbn [rename_formula];rewrite R.result_ren,support_ren;reflexivity. Qed.
Lemma row_sub P M b j x f : subst_formula f (row P M b j x) =
  row (F.sub f P) (sb f M) (sb f b) (sb f j) (sb f x).
Proof. unfold row;cbn [subst_formula];rewrite R.result_sub,support_sub;reflexivity. Qed.
Lemma stage_ren P M b j f : rename_formula f (stage P M b j) =
  stage (F.ren f P) (rn f M) (rn f b) (rn f j).
Proof. unfold stage;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,row_ren,F.lift_ren,
  !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma stage_sub P M b j f : subst_formula f (stage P M b j) =
  stage (F.sub f P) (sb f M) (sb f b) (sb f j).
Proof. unfold stage;rewrite ArithmeticUniversalBlocks.block_subst,row_sub,F.lift_sub,
  !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma level_sub P M b j f : subst_formula f (level P M b j) =
  level (F.sub f P) (sb f M) (sb f b) (sb f j).
Proof. unfold level;cbn [subst_formula];rewrite stage_sub;reflexivity. Qed.
Lemma level_bounded P M b j : bounded (level P M b j).
Proof. apply bounded_imp;[constructor|apply alls_bounded,bounded_imp;[apply R.result_bounded|]].
  apply alls_bounded,bounded_imp;[constructor|apply I.at_bounded]. Qed.

Definition use_stage G P M b j x (ih : derives G (stage P M b j))
  (bound : derives G (Le x (normal_bound (F.origin P)))) (h : derives G (R.result false (F.origin P) j x)) :
  derives G (support P M b j x).
Proof.
  pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ (fun _=>x) (fun _ _=>bound) ih) as take.
  rewrite row_sub,F.assign_family,!ArithmeticLocalAssignments.assign_up in take;exact (imp_elim _ _ _ take h).
Defined.
Definition use_support G P M b j x e (h : derives G (support P M b j x))
  (span : derives G (Le (reserve e M j) b)) : derives G (I.at_code (window P e) x).
Proof.
  assert (eb:derives G (Le e b)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact span]).
  pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ (fun _=>e) (fun _ _=>eb) h) as take.
  rewrite demand_sub,F.assign_family,!ArithmeticLocalAssignments.assign_up in take;exact (imp_elim _ _ _ take span).
Defined.
Definition extract G P L k C t A
  (h : derives G (I.at_code P (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [k;C;t;A])))
  (fact : derives G (ArithmeticCheckerFacts.fact L (R.carrier (F.origin P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A])) :
  derives G (F.spec P k C t A).
Proof.
  pose (f:=fun i=>match i with 0=>A|1=>t|2=>C|_=>k end).
  assert (hb:forall i,i<4->derives G (Le (f i) (normal_bound (F.origin P)))).
  { intros [|[|[|[|i]]]] hi;try lia;unfold f;apply ArithmeticDiscreteOrder.reflects;
    first [exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] 0 fact)
          |exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] 1 fact)
          |exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] 2 fact)
          |exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] 3 fact)]. }
  pose proof (ArithmeticUniversalBlocks.assigned 4 G _ _ f hb h) as s.
  rewrite I.code_case_subst,ArithmeticTypedFamilyInvariant.family_assign,!ArithmeticLocalAssignments.assign_up in s.
  exact (imp_elim _ _ _ s (eq_reflexivity _ _)).
Defined.

Definition child G P M b j T L e a k C t A
  (ih : derives G (stage P M b j))
  (tables : derives G (R.state (F.origin P) j T L))
  (bt : derives G (Le T (R.pool_limit (F.origin P)))) (bl : derives G (Le L (R.pool_limit (F.origin P))))
  (h : derives G (ArithmeticCheckerFacts.fact L (R.carrier (F.origin P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A]))
  (extent : derives G (Le a (Succ M))) (span : derives G (Le (reserve e M (Succ j)) b)) :
  derives G (F.spec (window P (Add a e)) k C t A).
Proof.
  pose (x:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [k;C;t;A]).
  assert (hr:derives G (R.result false (F.origin P) j x)).
  { eapply R.introduce_point;[exact bt|exact bl|apply and_intro;[exact tables|eapply and_right;exact h]]. }
  eapply extract;[|exact h]. eapply use_support;[eapply use_stage;[exact ih|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact h|exact hr]|].
  eapply transitive;[apply debit,extent|exact span].
Defined.
(** Each case receives a literal rule evaluated in the shorter table. A
    recursive proof can specialize the preceding stage at any affordable
    reach. The case deduction itself is required of the particular rule. *)
Definition exposed P M b j x := Imp (R.result true (F.origin P) j x) (support P M b (Succ j) x).
Definition cases P M b j := alls 1 (normal_bound (F.origin P))
  (exposed (F.lift 1 P) (up 1 M) (up 1 b) (up 1 j) (Var 0)).
Definition empty G P M b : derives G (stage P M b Zero).
Proof.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
  eapply (R.no_row _ (F.origin (F.lift 1 P)) (Var 0));[apply ArithmeticSuccessorDeductions.successor_monotone,under,here|apply here].
Defined.
Definition advance G P M b j (bound : derives G (Le (Succ j) (R.carrier (F.origin P))))
  (laws : derives G (cases P M b j)) : derives G (stage P M b (Succ j)).
Proof.
  pose proof (fresh 1 _ _ _ laws) as active.
  pose proof (push 1 (normal_bound (F.origin P)) G _ bound) as limit.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply imp_elim;[apply under;exact active|]. eapply (R.expose_row _ (F.origin (F.lift 1 P)) (up 1 j) (Var 0));[apply under;exact limit
    |apply ArithmeticSuccessorDeductions.successor_monotone,under,here|apply here].
Defined.
Local Lemma family_inst P t : F.sub (replace_zero t) (F.ren S P)=P.
Proof. unfold F.sub,F.ren;rewrite F.action_comp;rewrite <-(F.action_id P) at 2.
  apply F.action_ext;intro x;apply instantiate_shift_term. Qed.
Local Lemma family_next P : F.sub next_subst (F.ren S P)=F.ren S P.
Proof. unfold F.sub,F.ren;rewrite F.action_comp;apply F.action_ext;intro x;apply next_shift. Qed.
Definition case_deductions G P M b := forall J f,
  (forall A, derives G A -> derives J (rename_formula f A)) -> forall j,
  derives J (Le (Succ j) (R.carrier (F.origin (F.ren f P)))) ->
  derives J (stage (F.ren f P) (rn f M) (rn f b) j) ->
  derives J (cases (F.ren f P) (rn f M) (rn f b) j).
Definition induction G P M b k (laws : case_deductions G P M b) :
  derives G (level P M b k).
Proof.
  pose (property:=level (F.ren S P) (shift_term M) (shift_term b) (Var 0)).
  assert (every:derives G (All property)).
  { apply induct;[apply level_bounded| |].
    - unfold property,inst;rewrite level_sub,family_inst,!instantiate_shift_term. apply imp_intro,empty.
    - apply all_intro,imp_intro;unfold property;rewrite level_sub,family_next,!next_shift.
      apply imp_intro. eapply advance;[apply here|]. eapply (laws _ S _ (Var 0));[apply here|].
      eapply imp_elim;[apply under,here|].
      eapply transitive;[apply successor_right,reflexive|apply here].
      Unshelve. intros A d;apply under,under;exact (renaming _ _ S d). }
  pose proof (all_elim _ _ k every) as h. unfold property,inst in h;
    rewrite level_sub,family_inst,!instantiate_shift_term in h;exact h.
Defined.
Definition original_typing G P M b d C t A
  (model : derives G (conditions (F.origin P))) (typing : derives G (ArithmeticTypedEnvironmentSyntax.typing (F.origin P) d C t A))
  (laws : case_deductions G P M b) :
  derives G (support P M b (R.carrier (F.origin P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [d;C;t;A])).
Proof.
  eapply use_stage;[exact (imp_elim _ _ _ (induction G P M b _ laws) (reflexive _ _))
    |apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact typing|apply R.from_typing;assumption].
Defined.
End ArithmeticFusedSourceRange.
Print Assumptions ArithmeticFusedSourceRange.child.
Print Assumptions ArithmeticFusedSourceRange.original_typing.
