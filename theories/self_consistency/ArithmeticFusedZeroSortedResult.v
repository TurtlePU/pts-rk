(** Join subject and codomain calls in their SAME actual compact worker.
    Functionality identifies the two codomain values; sort preservation
    supplies its literal original sort. No comparison observer is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticFactTransport ArithmeticHereditaryFunctionality ArithmeticFusedBinderAssembly ArithmeticFusedZeroTypedApplication ArithmeticArgumentPruning
 ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticTypedVariable.
Module ArithmeticFusedZeroSortedResult.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Definition sorted J n D V b:=And (ArithmeticTypedEnvironmentSyntax.typing J n D V (sort b))
 (ArithmeticHereditaryNormalSyntax.normal J n V).
Lemma sorted_ren J n D V b f:rename_formula f (sorted J n D V b)=sorted (rename_parameters f J)
 (rename_term f n) (rename_term f D) (rename_term f V) (rename_term f b).
Proof. unfold sorted;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition classifier_point G J K k C n D E B b V W S
 (MK:derives G (conditions K)) (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E B V))
 (PT:derives G (ArithmeticTypedReplacementSyntax.point J J (worker_bound K) (worker_table K) Zero k C n D E B (sort b) W S)):
 derives G (sorted J n D V b).
Proof.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker K) Zero n E B V W
 (ArithmeticFusedBinderAssembly.functional G K MK) RV (and_left _ _ _ PT)) as EQ.
 pose proof (ArithmeticFusedZeroTypedApplication.at_sort G J K J Zero k C n D E B b W S MK PT) as TS.
 apply and_intro.
 - exact (ArithmeticFactTransport.transport G (normal_table J) (Succ (normal_bound J))
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;W;sort b] [n;D;V;sort b]
   (eq_reflexivity G n,(eq_reflexivity G D,(symmetry G V W EQ,(eq_reflexivity G (sort b),tt)))) TS).
 - exact (ArithmeticFactTransport.transport G (normal_table J) (Succ (normal_bound J)) ArithmeticCheckerProgram.Lookup
   [n;W] [n;V] (eq_reflexivity G n,(symmetry G V W EQ,tt)) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ PT))))).
Defined.
Definition classifier G J K L k C n D E B b V (MK:derives G (conditions K))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E B V))
 (RT:derives G (ArithmeticTypedReplacementSyntax.result J J L (worker_bound K) (worker_table K) Zero k C n D E B (sort b))):
 derives G (sorted J n D V b).
Proof.
 pose proof (push 2 L G _ MK) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 L G _ RV) as PV;unfold raise in PV;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PV.
 eapply (eliminate 2 L);[|exact RT];unfold raise;rewrite sorted_ren.
 exact (classifier_point _ (up_parameters 2 J) (up_parameters 2 K) (up 2 k) (up 2 C)
 (up 2 n) (up 2 D) (up 2 E) (up 2 B) (up 2 b) (up 2 V) (Var 1) (Var 0)
 (under _ _ _ PM) (under _ _ _ PV) (here _ _)).
Defined.
Definition point J K k C n D E t B b u V:=And
 (ArithmeticTypedReplacementSyntax.point J J (worker_bound K) (worker_table K) Zero k C n D E t B u V)
 (sorted J n D V b).
Definition result J K L k C n D E t B b:=exists_block 2 L
 (point (up_parameters 2 J) (up_parameters 2 K) (up 2 k) (up 2 C) (up 2 n) (up 2 D)
 (up 2 E) (up 2 t) (up 2 B) (up 2 b) (Var 1) (Var 0)).
Lemma sorted_sub J n D V b f:subst_formula f (sorted J n D V b)=sorted (subst_parameters f J)
 (subst_term f n) (subst_term f D) (subst_term f V) (subst_term f b).
Proof. unfold sorted;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,
 ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma point_ren J K k C n D E t B b u V f:rename_formula f (point J K k C n D E t B b u V)=point
 (rename_parameters f J) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D)
 (rename_term f E) (rename_term f t) (rename_term f B) (rename_term f b) (rename_term f u) (rename_term f V).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypedReplacementSyntax.point_rename,sorted_ren;reflexivity. Qed.
Lemma point_sub J K k C n D E t B b u V f:subst_formula f (point J K k C n D E t B b u V)=point
 (subst_parameters f J) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D)
 (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f b) (subst_term f u) (subst_term f V).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticTypedReplacementSyntax.point_subst,sorted_sub;reflexivity. Qed.
Lemma point_bounded J K k C n D E t B b u V:bounded (point J K k C n D E t B b u V).
Proof. unfold point,sorted;apply bounded_and;[apply ArithmeticTypedReplacementSyntax.point_bounded|apply bounded_and;
 [apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded]]. Qed.
Lemma result_bounded J K L k C n D E t B b:bounded (result J K L k C n D E t B b).
Proof. apply exists_bounded,point_bounded. Qed.
Definition join G J K L k C n D E t B b (MK:derives G (conditions K))
 (RB:derives G (ArithmeticTypedReplacementSyntax.result J J L (worker_bound K) (worker_table K) Zero k C n D E t B))
 (RT:derives G (ArithmeticTypedReplacementSyntax.result J J L (worker_bound K) (worker_table K) Zero k C n D E B (sort b))):
 derives G (result J K L k C n D E t B b).
Proof.
 pose proof (push 2 L G _ MK) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 L G _ RT) as PT;unfold raise in PT;rewrite ArithmeticTypedReplacementSyntax.result_rename in PT.
 unfold result;eapply ArithmeticBoundedBlockMapping.map_block;[|exact RB].
 apply and_intro;[apply here|].
 eapply (classifier _ (up_parameters 2 J) (up_parameters 2 K) (up 2 L) (up 2 k) (up 2 C)
 (up 2 n) (up 2 D) (up 2 E) (up 2 B) (up 2 b) (Var 0));
 [apply under;exact PM|eapply and_left;eapply and_right;apply here|apply under;exact PT].
Defined.
End ArithmeticFusedZeroSortedResult.
Print Assumptions ArithmeticFusedZeroSortedResult.classifier.
Print Assumptions ArithmeticFusedZeroSortedResult.join.
