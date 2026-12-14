(** A rank-one dependent application carries the sort of its own codomain
    along with its zero-body reset. These two finite witnesses are the
    input for the next functional result along the same spine. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticTypedLiftOperations ArithmeticTypedProductGrades ArithmeticTypedVariable
 ArithmeticContextInsertionSyntax ArithmeticTypedLambdaBody ArithmeticNormalizedProgram ArithmeticFusedBetaReset ArithmeticFusedZeroHead ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedBinderAssembly ArithmeticJointStructuralCases ArithmeticFusedReturnedProduct ArithmeticWorkerBodyParallelResetGrade ArithmeticWorkerBodyParallelRoot ArithmeticFusedReturnedOrigin.
Module ArithmeticFusedSpineCertificate.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation born:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation md:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation ren:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation sub:=ArithmeticTypedSingleSetup.subst_parameters.
Local Abbreviation upH:=ArithmeticTypedSingleSetup.up_parameters.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation lower H:=(ArithmeticFusedBetaReset.lower H Zero).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation grades:=ArithmeticFusedReturnedProduct.grades.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition point H n D A t X Z u b j:=And (lower H n D A t X Z u Zero j)
 (And (typing (born H) (Succ n)(ext D X) Z (sort b)) (And (grd (born H) b j) (And (nf (born H) (Succ n) Z) (typing (src H) n D u X)))).
Definition state H n D A t X Z u:=exists_block 2 (syntax_bound (src H))
 (point (upH 2 H)(up 2 n)(up 2 D)(up 2 A)(up 2 t)(up 2 X)(up 2 Z)(up 2 u)(Var 1)(Var 0)).
Lemma point_ren H n D A t X Z u b j f:rename_formula f (point H n D A t X Z u b j)=
 point (ren f H)(rn f n)(rn f D)(rn f A)(rn f t)(rn f X)(rn f Z)(rn f u)(rn f b)(rn f j).
Proof. unfold point,ArithmeticFusedBetaReset.lower,grd;cbn [rename_formula];rewrite !typing_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticFusedBetaReset.result_rename,ArithmeticCheckerFacts.fact_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma state_ren H n D A t X Z u f:rename_formula f (state H n D A t X Z u)=state (ren f H)(rn f n)(rn f D)(rn f A)(rn f t)(rn f X)(rn f Z)(rn f u).
Proof. unfold state;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 unfold upH,ren;rewrite !ArithmeticTypedSingleSetup.map_parameters_compose;f_equal;f_equal;apply ArithmeticTypedSingleSetup.map_parameters_ext.
 intro z;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma reset_sub H r n D X u f:subst_formula f (ArithmeticFusedBetaReset.result H r n D X u)=
 ArithmeticFusedBetaReset.result (sub f H)(st f r)(st f n)(st f D)(st f X)(st f u).
Proof. unfold ArithmeticFusedBetaReset.result,BEx;cbn [subst_formula subst_term];rewrite ArithmeticFusedBetaReset.point_subst,!ArithmeticDigitSubstitution.lift_shift.
 unfold sub,ren;rewrite !ArithmeticTypedSingleSetup.map_parameters_compose;f_equal;f_equal;f_equal;apply ArithmeticTypedSingleSetup.map_parameters_ext;intro z;apply ArithmeticDigitSubstitution.lift_shift.
Qed.
Lemma point_sub H n D A t X Z u b j f:subst_formula f (point H n D A t X Z u b j)=
 point (sub f H)(st f n)(st f D)(st f A)(st f t)(st f X)(st f Z)(st f u)(st f b)(st f j).
Proof. unfold point,ArithmeticFusedBetaReset.lower,grd;cbn [subst_formula];rewrite !typing_subst,!ArithmeticHereditaryNormalSyntax.normal_subst,
 reset_sub,ArithmeticCheckerFacts.fact_subst,!ArithmeticContextInsertionSyntax.binary_subst,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma state_bounded H n D A t X Z u:bounded (state H n D A t X Z u).
Proof. unfold state,point;apply exists_bounded;repeat first [apply ArithmeticFusedBetaReset.lower_bounded|apply typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and]. Qed.
Record call G H n D A t X Z u:Type:=Call {
 model:derives G (md H);
 operator:derives G (typing (src H) n D (lam A t)(pi X Z));
 normal:derives G (nf (src H) n (lam A t));
 operand:derives G (typing (src H) n D u X);
 value:derives G (nf (src H) n u)}.
Arguments model {G H n D A t X Z u} _.
Arguments operator {G H n D A t X Z u} _.
Arguments normal {G H n D A t X Z u} _.
Arguments operand {G H n D A t X Z u} _.
Arguments value {G H n D A t X Z u} _.
Definition transfer G K f (m:move G K f) H n D A t X Z u (F:call G H n D A t X Z u):call K
 (ren f H)(rn f n)(rn f D)(rn f A)(rn f t)(rn f X)(rn f Z)(rn f u).
Proof. constructor.
 - rewrite <-ArithmeticTypedSingleSetup.conditions_rename;exact (m _ (model F)).
 - pose proof (m _ (operator F)) as z;rewrite typing_rename,!ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - pose proof (m _ (normal F)) as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - pose proof (m _ (operand F)) as z;rewrite typing_rename in z;exact z.
 - pose proof (m _ (value F)) as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z.
Qed.
Definition put G H n D A t X Z u a i b j (K:call G H n D A t X Z u) (C:derives G (grades (src H) n D X Z a i b j))
 (I:derives G (Le i Zero)) (J:derives G (Le j (Succ Zero))):derives G (state H n D A t X Z u).
Proof.
 pose proof (ArithmeticTypedSingleSetup.models _ _ (model K)) as hm;pose proof (ArithmeticTypedLiftSetup.source_model _ _ hm) as mq.
 pose proof (and_left _ _ _ C) as dom;pose proof (and_right _ _ _ C) as cod.
 pose proof (ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.LamNode n A t mq (normal K)) as kids.
 pose proof (ArithmeticTypedLambdaBody.body _ _ _ _ _ n D A t X Z (normal_model _ _ mq) (and_left _ _ _ kids) (operator K)) as bind.
 pose proof (and_left _ _ _ bind) as eq.
 assert (nx:derives G (nf (src H) n X)) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ kids)];eqs).
 assert (nb:derives G (grd (src H) b j)) by (get cod).
 unfold state;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun k=>match k with 0=>j|_=>b end)).
 - intros [|[|k]] hk;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G _ _ Natural [b;j] 1 nb)|exact (ArithmeticCheckerFacts.field_bound G _ _ Natural [b;j] 0 nb)].
 - rewrite point_sub,ArithmeticTypedSingleSetup.parameters_assign,!ArithmeticLocalAssignments.assign_up;cbn [subst_term].
   apply and_intro;[unfold ArithmeticFusedBetaReset.lower;apply and_intro;[apply reflexive|apply and_intro;[exact J|apply and_intro;[exact eq|apply and_intro]]]|apply and_intro].
   + exact (ArithmeticFusedBetaReset.source_fact _ _ ArithmeticNormalizedProgram.Typing _ (model K) (and_right _ _ _ bind)).
   + apply and_intro;[exact (ArithmeticFusedBetaReset.source_fact _ _ ArithmeticNormalizedProgram.Normal _ (model K) (and_right _ _ _ kids))|].
     eapply (ArithmeticFusedBetaReset.construct G H Zero n D X u a i);[exact (model K)|get dom|exact nx|exact (operand K)|exact (value K)|get dom|exact I|apply zero].
   + exact (ArithmeticFusedBetaReset.source_fact _ _ ArithmeticNormalizedProgram.Typing _ (model K) (and_left _ _ _ cod)).
   + apply and_intro;[|apply and_intro;[exact (ArithmeticFusedBetaReset.source_fact _ _ ArithmeticNormalizedProgram.Normal _ (model K) (ArithmeticWorkerBodyParallelRoot.codomain _ _ _ _ _ _ _ _ mq (operator K)))|exact (operand K)]]. exact (ArithmeticJointStructuralCases.original_fact _ (src H)(born H) Natural [b;j] mq (ArithmeticTypedLiftSetup.new_source_model _ _ hm)
     (ArithmeticTypedLiftOperations.source_cover _ _ hm) nb).
Qed.
Definition local_result G H n D A t X Z u r C a i b j (K:call G H n D A t X Z u) (L:derives G (Le r (Succ Zero)))
 (F:derives G (ArithmeticWorkerBodyParallelResetGrade.fields (src H) n D A t (pi X Z) r C a i b j)):derives G (state H n D A t X Z u).
Proof.
 assert (same:derives G (Eq (pi X Z) (pi A C))) by (get F).
 pose proof (symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ same)) as dom.
 pose proof (symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ same)) as cod.
 assert (ctx:derives G (Eq (ext D A)(ext D X))) by (apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact dom]).
 assert (bnd:derives G (ArithmeticTypedProductGrades.bounds i j r)) by (get F).
 eapply (put _ H n D A t X Z u a i b j);[exact K| |apply reflects;eapply transitive;[eapply and_left;exact bnd|exact L]|eapply transitive;[eapply and_right;exact bnd|exact L]].
 apply and_intro;apply and_intro;first [solve [get F]|solve [eapply ArithmeticFactTransport.transport;[|exact (ltac:(get F):derives G (typing (src H) n D A (sort a)))];eqs]|
 solve [eapply ArithmeticFactTransport.transport;[|exact (ltac:(get F):derives G (typing (src H)(Succ n)(ext D A) C (sort b)))];eqs]].
Qed.
Theorem initial G H n D A t X Z u r (K:call G H n D A t X Z u) (L:derives G (Le r (Succ Zero)))
 (F:derives G (ArithmeticWorkerBodyParallelResetGrade.exposed (src H) n D A t (pi X Z) r)):derives G (state H n D A t X Z u).
Proof.
 eapply (eliminate 5 (normal_bound (src H)));[|exact F];unfold raise;rewrite state_ren.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound (src H)) G A0);pose proof (here ctx A0) as h end.
 eapply (local_result _ _ _ _ _ _ _ _ _ (up 5 r)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0));[exact (transfer _ _ _ mv _ _ _ _ _ _ _ _ K)|exact (mv _ L)|].
 unfold up in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
Qed.
Theorem from_result G O H k C n D ann body T r X Z A t u (K:call G H n D A t X Z u) (L:derives G (Le r (Succ Zero)))
 (F:derives G (ArithmeticFusedReturnedOrigin.result O (src H) k C n D ann body T r X Z)):derives G (state H n D A t X Z u).
Proof.
 eapply (eliminate 5 (normal_bound O));[|exact F];unfold raise;rewrite state_ren.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound O) G A0);pose proof (here ctx A0) as prev end.
 pose proof (and_left _ _ _ prev) as fs.
 assert (bounds:derives _ (ArithmeticTypedProductGrades.bounds (Var 2)(Var 0)(up 5 r))) by (get fs).
 eapply (put _ _ _ _ _ _ _ _ _ (Var 3) (Var 2) (Var 1) (Var 0));[exact (transfer _ _ _ mv _ _ _ _ _ _ _ _ K)|eapply and_right;exact prev| |].
 - apply reflects;eapply transitive;[eapply and_left;exact bounds|exact (mv _ L)].
 - eapply transitive;[eapply and_right;exact bounds|exact (mv _ L)].
Qed.
Theorem from_origin G O H k C n D old T r X Z A t u (K:call G H n D A t X Z u) (L:derives G (Le r (Succ Zero)))
 (F:derives G (ArithmeticFusedReturnedOrigin.origin O (src H) k C n D old T r X Z)):derives G (state H n D A t X Z u).
Proof.
 eapply (eliminate 2 old);[|exact F];unfold raise;rewrite state_ren.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 old G A0);pose proof (here ctx A0) as prev end.
 eapply (from_result _ (up_parameters 2 O) _ (up 2 k) (up 2 C) _ _ (Var 1)(Var 0)(up 2 T)(up 2 r));[exact (transfer _ _ _ mv _ _ _ _ _ _ _ _ K)|exact (mv _ L)|get prev].
Qed.
End ArithmeticFusedSpineCertificate.
Print Assumptions ArithmeticFusedSpineCertificate.from_origin.
