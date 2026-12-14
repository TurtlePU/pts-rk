(** Bounded induction on the actual normalized source row. Both a window of
    insertions and a binder grade can be chosen anew at a strict premise.
    The physical seed and the original row carrier are fixed throughout. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingRowDescent ArithmeticTypedFamilyInvariant ArithmeticFusedFutureFrameFamily ArithmeticFusedSourceRange
 ArithmeticFusedPathBudget.
Module ArithmeticFusedStagedSource.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module F := ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Module R := ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0 := ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Module I := ArithmeticTypedFamilyInvariant.ArithmeticTypedFamilyInvariant.
Local Abbreviation rn := rename_term.
Local Abbreviation sb := subst_term.
Local Abbreviation carrier P := (R.carrier (F.origin P)).

(** A fixed parameter can carry the physical seed alone or both the seed
    and the observer of a captured closure. Its action follows the binders
    of the arithmetic formula. Both instances use the same row induction. *)
Record observation := Observation {
 payload : Type;
 move : (term -> term) -> payload -> payload;
 move_ext : forall p f h, (forall x, f x = h x) -> move f p = move h p;
 move_comp : forall p f h, move f (move h p) = move (fun x => f (h x)) p;
 move_id : forall p, move (fun x => x) p = p;
 result_schema : I.signature;
 at_grade : F.family -> payload -> term -> I.schema_family result_schema;
 origin_at : forall P data g, I.schema_origin result_schema (at_grade P data g) = F.origin P;
 action_at : forall P data g f, I.schema_action result_schema f (at_grade P data g) =
   at_grade (F.action f P) (move f data) (f g)
}.
Section Stages.
Variable obs : observation.
Local Abbreviation schema := (result_schema obs).
Local Abbreviation entry := (at_grade obs).
Local Abbreviation lift_data n := (move obs (rn (fun i => n+i))).
Lemma lift_data_sub n p f : move obs (sb (ArithmeticGroundHornSyntax.lifts n f)) (lift_data n p) =
 lift_data n (move obs (sb f) p).
Proof. rewrite !move_comp;apply move_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma assign_data n p a : move obs (sb (ArithmeticLocalAssignments.assign n a)) (lift_data n p) = p.
Proof. rewrite move_comp;rewrite <-(move_id obs p) at 2;apply move_ext;apply ArithmeticLocalAssignments.assign_up. Qed.
Lemma inst_data t p : move obs (sb (replace_zero t)) (move obs (rn S) p) = p.
Proof. rewrite move_comp;rewrite <-(move_id obs p) at 2;apply move_ext;apply instantiate_shift_term. Qed.
Lemma next_data p : move obs (sb next_subst) (move obs (rn S) p) = move obs (rn S) p.
Proof. rewrite move_comp;apply move_ext;intro t;apply next_shift. Qed.

Definition demand P seed M b j x e g :=
 Imp (Le (S0.reserve e M j) b)
 (Imp (Le (Add g j) (carrier P)) (I.at_code schema (entry (S0.window P e) seed g) x)).
(** A single bound covers both independent choices. The two tighter
    inequalities in demand determine exactly which choices have content. *)
Definition support P seed M b j x := alls 2 (Add b (carrier P))
 (demand (F.lift 2 P) (lift_data 2 seed) (up 2 M) (up 2 b) (up 2 j) (up 2 x) (Var 1) (Var 0)).
Definition row literal P seed M b j x := Imp (R.result literal (F.origin P) j x)
 (support P seed M b (if literal then Succ j else j) x).
Definition rows literal P seed M b j := alls 1 (normal_bound (F.origin P))
 (row literal (F.lift 1 P) (lift_data 1 seed) (up 1 M) (up 1 b) (up 1 j) (Var 0)).
Definition level P seed M b j := Imp (Le j (carrier P)) (rows false P seed M b j).

Lemma demand_sub P seed M b j x e g f : subst_formula f (demand P seed M b j x e g) =
 demand (F.sub f P) (move obs (sb f) seed) (sb f M) (sb f b) (sb f j) (sb f x) (sb f e) (sb f g).
Proof. unfold demand;cbn [subst_formula];rewrite I.at_code_subst;unfold I.subst_family;rewrite action_at;reflexivity. Qed.
Lemma support_sub P seed M b j x f : subst_formula f (support P seed M b j x) =
 support (F.sub f P) (move obs (sb f) seed) (sb f M) (sb f b) (sb f j) (sb f x).
Proof. unfold support;rewrite ArithmeticUniversalBlocks.block_subst,demand_sub,F.lift_sub,lift_data_sub,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_sub literal P seed M b j x f : subst_formula f (row literal P seed M b j x) =
 row literal (F.sub f P) (move obs (sb f) seed) (sb f M) (sb f b) (sb f j) (sb f x).
Proof. destruct literal;unfold row;cbn [subst_formula];rewrite R.result_sub,support_sub;reflexivity. Qed.
Lemma rows_sub literal P seed M b j f : subst_formula f (rows literal P seed M b j) =
 rows literal (F.sub f P) (move obs (sb f) seed) (sb f M) (sb f b) (sb f j).
Proof. unfold rows;rewrite ArithmeticUniversalBlocks.block_subst,row_sub,F.lift_sub,lift_data_sub,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma level_sub P seed M b j f : subst_formula f (level P seed M b j) =
 level (F.sub f P) (move obs (sb f) seed) (sb f M) (sb f b) (sb f j).
Proof. unfold level;cbn [subst_formula];rewrite rows_sub;reflexivity. Qed.
Lemma level_bounded P seed M b j : bounded (level P seed M b j).
Proof. apply bounded_imp;[constructor|apply alls_bounded,bounded_imp;[apply R.result_bounded|]].
 apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;[constructor|apply I.at_bounded]]. Qed.

Definition use_row G P seed M b j x (ih:derives G (rows false P seed M b j))
 (fit:derives G (Le x (normal_bound (F.origin P)))) (h:derives G (R.result false (F.origin P) j x)) :
 derives G (support P seed M b j x).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ (fun _=>x) (fun _ _=>fit) ih) as selected.
 rewrite row_sub,F.assign_family,assign_data,!ArithmeticLocalAssignments.assign_up in selected.
 exact (imp_elim _ _ _ selected h).
Defined.

Definition specialize G P seed M b j x e g (h:derives G (support P seed M b j x))
 (reach:derives G (Le (S0.reserve e M j) b)) (grade:derives G (Le (Add g j) (carrier P))) :
 derives G (I.at_code schema (entry (S0.window P e) seed g) x).
Proof.
 pose (a:=fun i:nat=>match i with 0=>g|_=>e end).
 assert (fit:forall i,i<2->derives G (Le (a i) (Add b (carrier P)))).
 { intros [|[|i]] hi;cbn [a];try lia.
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
     eapply transitive;[exact grade|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
     eapply transitive;[exact reach|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ a fit h) as selected.
 rewrite demand_sub,F.assign_family,assign_data,!ArithmeticLocalAssignments.assign_up in selected.
 exact (imp_elim _ _ _ (imp_elim _ _ _ selected reach) grade).
Defined.

Definition at_typing G P seed g L k C t A
 (h:derives G (I.at_code schema (entry P seed g) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [k;C;t;A])))
 (fact:derives G (ArithmeticCheckerFacts.fact L (carrier P) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A])) :
 derives G ((I.schema_spec schema) (entry P seed g) k C t A).
Proof.
 pose (a:=fun i=>match i with 0=>A|1=>t|2=>C|_=>k end).
 assert (fit:forall i,i<4->derives G (Le (a i) (normal_bound (F.origin P)))).
 { intros [|[|[|[|i]]]] hi;try lia;unfold a;apply ArithmeticDiscreteOrder.reflects;
   first [exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] 0 fact)
         |exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] 1 fact)
         |exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] 2 fact)
         |exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] 3 fact)]. }
 unfold I.at_code in h;rewrite origin_at in h.
 pose proof (ArithmeticUniversalBlocks.assigned 4 G _ _ a fit h) as selected.
 rewrite I.code_case_subst,I.family_assign,!ArithmeticLocalAssignments.assign_up in selected.
 exact (imp_elim _ _ _ selected (eq_reflexivity _ _)).
Defined.

Definition child_within G P seed M b j T L e g k C t A
 (ih:derives G (rows false P seed M b j)) (tables:derives G (R.state (F.origin P) j T L))
 (bt:derives G (Le T (R.pool_limit (F.origin P)))) (bl:derives G (Le L (R.pool_limit (F.origin P))))
 (fact:derives G (ArithmeticCheckerFacts.fact L (carrier P) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A]))
 (reach:derives G (Le (S0.reserve e M j) b)) (grade:derives G (Le (Add g j) (carrier P))) :
 derives G ((I.schema_spec schema) (entry (S0.window P e) seed g) k C t A).
Proof.
 eapply at_typing;[|exact fact]. eapply specialize;[|exact reach|exact grade].
 eapply use_row;[exact ih|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact fact|].
 eapply R.introduce_point;[exact bt|exact bl|apply and_intro;[exact tables|eapply and_right;exact fact]].
Defined.

(** The strict call reads the actual premise in the shorter common least
    table. The caller chooses the grade independently of the added reach. *)
Definition child G P seed M b j T L e a g k C t A
 (ih:derives G (rows false P seed M b j)) (tables:derives G (R.state (F.origin P) j T L))
 (bt:derives G (Le T (R.pool_limit (F.origin P)))) (bl:derives G (Le L (R.pool_limit (F.origin P))))
 (fact:derives G (ArithmeticCheckerFacts.fact L (carrier P) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A]))
 (extent:derives G (Le a (Succ M))) (reach:derives G (Le (S0.reserve e M (Succ j)) b))
 (grade:derives G (Le (Add g j) (carrier P))) :
 derives G ((I.schema_spec schema) (entry (S0.window P (Add a e)) seed g) k C t A).
Proof.
 eapply child_within;[exact ih|exact tables|exact bt|exact bl|exact fact| |exact grade].
 eapply transitive;[apply S0.debit,extent|exact reach].
Defined.

Definition child_grades G P g j (parent:derives G (Le (Add g (Succ j)) (carrier P))) :
 derives G (And (Le (Add g j) (carrier P)) (Le (Add (Succ g) j) (carrier P))).
Proof.
 apply and_intro;[|exact (ArithmeticFusedPathBudget.descend _ _ _ _ parent)].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,successor_right,reflexive|exact parent].
Defined.

Definition empty G P seed M b : derives G (rows false P seed M b Zero).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 eapply (R.no_row _ (F.origin (F.lift 1 P)) (Var 0));[apply ArithmeticSuccessorDeductions.successor_monotone,under,here|apply here].
Defined.
Definition advance G P seed M b j (bound:derives G (Le (Succ j) (carrier P)))
 (laws:derives G (rows true P seed M b j)) : derives G (rows false P seed M b (Succ j)).
Proof.
 pose proof (fresh 1 _ _ _ laws) as active.
 pose proof (push 1 (normal_bound (F.origin P)) G _ bound) as limit.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply imp_elim;[apply under;exact active|]. eapply (R.expose_row _ (F.origin (F.lift 1 P)) (up 1 j) (Var 0));
 [apply under;exact limit|apply ArithmeticSuccessorDeductions.successor_monotone,under,here|apply here].
Defined.

Definition case_deductions G P seed M b := forall J f,
 (forall A, derives G A -> derives J (rename_formula f A)) -> forall j,
 derives J (Le (Succ j) (carrier (F.ren f P))) ->
 derives J (rows false (F.ren f P) (move obs (rn f) seed) (rn f M) (rn f b) j) ->
 derives J (rows true (F.ren f P) (move obs (rn f) seed) (rn f M) (rn f b) j).
Definition induction G P seed M b k (laws:case_deductions G P seed M b) : derives G (level P seed M b k).
Proof.
 pose (property:=level (F.ren S P) (move obs (rn S) seed) (shift_term M) (shift_term b) (Var 0)).
 assert (family_next: F.sub next_subst (F.ren S P)=F.ren S P).
 { unfold F.sub,F.ren;rewrite F.action_comp;apply F.action_ext;intro t;apply next_shift. }
 assert (every:derives G (All property)).
 { apply induct;[apply level_bounded| |].
   - unfold property,inst;rewrite level_sub,F.family_inst,inst_data,!instantiate_shift_term. apply imp_intro,empty.
   - apply all_intro,imp_intro;unfold property;rewrite level_sub,family_next,next_data,!next_shift.
     apply imp_intro. eapply advance;[apply here|]. eapply (laws _ S _ (Var 0));[apply here|].
     eapply imp_elim;[apply under,here|]. eapply transitive;[apply successor_right,reflexive|apply here].
     Unshelve. intros A d;apply under,under;exact (renaming _ _ S d). }
 pose proof (all_elim _ _ k every) as finished. unfold property,inst in finished.
 rewrite level_sub,F.family_inst,inst_data,!instantiate_shift_term in finished;exact finished.
Defined.
Definition original_typing G P seed M b e k C t A
 (model:derives G (conditions (F.origin P))) (typing:derives G (ArithmeticTypedEnvironmentSyntax.typing (F.origin P) k C t A))
 (laws:case_deductions G P seed M b) (reach:derives G (Le (S0.reserve e M (carrier P)) b)) :
 derives G ((I.schema_spec schema) (entry (S0.window P e) seed Zero) k C t A).
Proof.
 eapply at_typing;[|exact typing]. eapply specialize;[|exact reach|apply left_equality with (s:=carrier P);
   [apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive]].
 eapply use_row;[exact (imp_elim _ _ _ (induction G P seed M b _ laws) (reflexive _ _))
  |apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact typing|apply R.from_typing;assumption].
Defined.
End Stages.
End ArithmeticFusedStagedSource.
