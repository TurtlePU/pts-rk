(** Both source windows already expose the first substitution and a suffix
    of greedy sweeps. At a normal endpoint that very substitution has a
    literal ReadN, with a uniform carrier independent of the contractum. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalStepProgram
 ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticGreedyResidualReadback ArithmeticGreedyContractumScope ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticTypedSourceParallelContractum ArithmeticConstructedStandardReadbackSyntax ArithmeticLambdaWorkerProfile
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGreedyResidualEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation subbed:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Definition point q B n t x u y:=And (subbed q t x y) (out B n y u).
Definition result q B n t x u:=BEx (q 0) (point (ren S q) (shift_term B) (shift_term n) (shift_term t) (shift_term x) (shift_term u) (Var 0)).
Lemma point_ren q B n t x u y f:rename_formula f (point q B n t x u y)=point (ren f q) (rename_term f B) (rename_term f n)
 (rename_term f t) (rename_term f x) (rename_term f u) (rename_term f y).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticParallelPassViewSyntax.contracted_rename,ArithmeticConstructedStandardReadbackSyntax.package_rename;reflexivity. Qed.
Lemma point_sub q B n t x u y f:subst_formula f (point q B n t x u y)=point (sub f q) (subst_term f B) (subst_term f n)
 (subst_term f t) (subst_term f x) (subst_term f u) (subst_term f y).
Proof. unfold point,subbed;cbn [subst_formula];rewrite fact_subst,ArithmeticConstructedStandardReadbackSyntax.package_subst;reflexivity. Qed.
Lemma point_ext p q B n t x u y (E:forall i,p i=q i):point p B n t x u y=point q B n t x u y.
Proof. unfold point,subbed;rewrite (E 1),(E 2);reflexivity. Qed.
Lemma result_ren q B n t x u f:rename_formula f (result q B n t x u)=result (ren f q) (rename_term f B) (rename_term f n)
 (rename_term f t) (rename_term f x) (rename_term f u).
Proof. unfold result,BEx;cbn [rename_formula];rewrite point_ren,!rename_shift;f_equal;f_equal;apply point_ext;intro i;apply rename_shift. Qed.
Definition pack G q B n t x u y (Bound:derives G (Le y (q 0))) (F:derives G (subbed q t x y)) (H:derives G (out B n y u)):
 derives G (result q B n t x u).
Proof.
 apply (ex_intro _ _ y);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite point_sub,!instantiate_shift_term,
 (point_ext _ q _ _ _ _ _ _ (fun i=>instantiate_shift_term y (q i)));apply and_intro;[exact Bound|apply and_intro;assumption].
Defined.
Definition price P q N n r:=ArithmeticGreedyResidualReadback.budget q (ArithmeticGreedyContractumScope.carrier P (q 2)) (syntax_bound N) (normal_bound N) n r.
Lemma price_ren P q N n r f:rename_term f (price P q N n r)=price (rename_parameters f P) (ren f q) (rename_parameters f N) (rename_term f n) (rename_term f r).
Proof. unfold price;rewrite ArithmeticGreedyResidualReadback.budget_ren,ArithmeticGreedyContractumScope.carrier_ren;reflexivity. Qed.
Local Ltac carry m H law:=let e:=fresh in pose proof (m _ H) as e;rewrite law in e;exact e.
Definition contractum G P q N n t x y u r (MP:derives G (conditions P)) (M:derives G (frame q)) (MN:derives G (conditions N))
 (T:derives G (normal P (Succ n) t)) (X:derives G (normal P n x)) (NF:derives G (normal N n u))
 (Bound:derives G (Le y (q 0))) (F:derives G (subbed q t x y)) (H:derives G (prefix (q 0) (q 5) n y u r)):derives G (out (price P q N n r) n y u).
Proof.
 eapply (ArithmeticGreedyContractumScope.supply G P (q 2) (q 1) n t x y);[exact MP|eapply and_left;exact M|exact T|exact X|exact F|].
 intros K f m U MU SC;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,price_ren.
 pose (q':=ren f q);pose (N':=rename_parameters f N). pose proof (m _ MN) as mm;rewrite conditions_rename in mm.
 rewrite ArithmeticGreedyContractumScope.carrier_ren in MU,SC.
 eapply (ArithmeticGreedyResidualReadback.from_prefix K q' (ArithmeticGreedyContractumScope.carrier (rename_parameters f P) (q' 2)) U
 (syntax_bound N') (syntax_table N') (normal_bound N') (normal_table N')).
 - carry m M ArithmeticParallelPassObservation.frame_rename. - exact MU. - exact (original_model K N' mm).
 - exact (normal_model K N' mm). - exact (m _ Bound). - exact SC.
 - carry m H ArithmeticLambdaWorkerProfile.prefix_rename. - carry m NF normal_rename.
Defined.
Theorem read G P q N n t x u r L (MP:derives G (conditions P)) (M:derives G (frame q)) (MN:derives G (conditions N))
 (T:derives G (normal P (Succ n) t)) (X:derives G (normal P n x)) (NF:derives G (normal N n u))
 (H:derives G (next q n t x L r u)):derives G (result q (price P q N n r) n t x u).
Proof.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite result_ren,price_ren.
 match goal with |-derives (?A::?K) _=>assert (m:move G (A::K) S) by (intros F Y;apply under,renaming;exact Y);pose proof (here K A) as h end.
 pose proof (and_right _ _ _ (and_right _ _ _ h)) as z;pose proof (and_left _ _ _ h) as b.
 eapply (pack _ _ _ _ _ _ _ (Var 0));[exact b|eapply and_left;exact z|].
 eapply contractum;[carry m MP conditions_rename|carry m M ArithmeticParallelPassObservation.frame_rename|carry m MN conditions_rename|
 carry m T normal_rename|carry m X normal_rename|carry m NF normal_rename|exact b|eapply and_left;exact z|eapply and_right;exact z].
Qed.
End ArithmeticGreedyResidualEndpoint.
Print Assumptions ArithmeticGreedyResidualEndpoint.read.
