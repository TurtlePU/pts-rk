(** A nonapplication operator in the original normal applicative subtree
    is a genuine context variable. The typing rule supplies its numeric
    index and the lookup of the exact product used by the enclosing call. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedHeadCases ArithmeticTypedSourceFunctionHeads ArithmeticNormalInversion ArithmeticFusedZeroHead
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticSelectedVariableClassifier ArithmeticVariableIndexObservation
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticRankStampNodes
 ArithmeticOriginalApplicationOccurrences ArithmeticApplicationGradeDecoration ArithmeticPrefixVariableSyntax ArithmeticSourceModelWitnesses
 ArithmeticFusedSelectedSpineStart ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineView.
Module ArithmeticFusedSelectedSpineLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation point:=ArithmeticPrefixVariableSyntax.point.
Local Abbreviation leaf P n D t T:=(ArithmeticPrefixVariableSyntax.entry (syntax_bound P)(syntax_table P)(normal_bound P)n D t T).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact. Local Abbreviation branch:=ArithmeticFusedSelectedSpineView.branch.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Definition variable G P n D t name T (M:derives G(conditions P))(E:derives G(Eq t(var name)))(H:derives G(typing P n D t T)):
 derives G(leaf P n D t T).
Proof.
 assert (v:derives G(typing P n D (var name) T)) by (eapply ArithmeticFactTransport.transport;[|exact H];fields).
 eapply (ArithmeticVariableIndexObservation.observe G P n D name T _ M v);intros K f i m num;rewrite ArithmeticPrefixVariableSyntax.entry_rename.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm.
 pose proof (m _ v) as tv;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in tv.
 pose proof (m _ H) as h;rewrite typing_rename in h.
 pose proof (m _ E) as literal;cbn [rename_formula] in literal;rewrite ArithmeticArgumentPruning.unary_rename in literal.
 eapply (ArithmeticPrefixVariableSyntax.introduce _ _ _ _ _ _ _ _ (rn f name)i).
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 2 h).
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 0 h).
 - apply and_intro;[exact literal|apply and_intro;[exact num|exact (ArithmeticSelectedVariableClassifier.at_index K (rename_parameters f P)(rn f n)(rn f D)(rn f name)i(rn f T) mm num tv)]].
Defined.
Definition leaf_or_app_checked G X n D t x T o (M:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(src:derives G(orig X n D t x T o)):
 derives G(Or (leaf (obs X)n D t (pi(o 0)(o 1)))(app_head t)).
Proof.
 pose (P:=obs X);pose (mm:=M);pose (input:=and_left _ _ _ src).
 assert (ty:derives G(typing P n D t (pi(o 0)(o 1)))) by field input.
 pose (atom:=and_left _ _ _ (ArithmeticFusedZeroHead.children G P AppNode n t x mm (and_left _ _ _ input))).
 eapply (ArithmeticTypedHeadCases.cases G P n D t (pi(o 0)(o 1)) _ mm ty).
 - intros J g isvar a m e;pose proof (m _ mm) as checked;rewrite conditions_rename in checked.
   pose proof (m _ ty) as h;rewrite typing_rename,binary_rename in h.
   destruct isvar.
   + cbn [rename_formula];rewrite ArithmeticPrefixVariableSyntax.entry_rename,binary_rename;apply or_left;exact (variable J (rename_parameters g P) (rn g n)(rn g D)(rn g t)a (pi(rn g(o 0))(rn g(o 1)))checked e h).
   + apply false_elim;eapply (ArithmeticTypedSourceFunctionHeads.impossible_sort J (rename_parameters g P)(rn g n)(rn g D)a (rn g(o 0))(rn g(o 1)));[exact checked|eapply ArithmeticFactTransport.transport;[|exact h];fields].
 - intros J g kind a b m e;pose proof (m _ mm) as checked;rewrite conditions_rename in checked.
   pose proof (m _ ty) as h;rewrite typing_rename,binary_rename in h.
   destruct kind.
   + apply false_elim;eapply (ArithmeticTypedSourceFunctionHeads.impossible_product J (rename_parameters g P)(rn g n)(rn g D)a b (rn g(o 0))(rn g(o 1)));[exact checked|eapply ArithmeticFactTransport.transport;[|exact h];fields].
   + apply false_elim;pose proof (m _ atom) as normal;rewrite ArithmeticNormalizedFacts.fact_rename in normal.
     eapply (ArithmeticNormalInversion.atomic_no_lambda J _ _ _ _ _ (rn g n)a b);[exact (normal_model J _ checked)|eapply ArithmeticFactTransport.transport;[|exact normal];fields].
   + cbn [rename_formula];rewrite app_ren;apply or_right.
     pose proof (eq_subst J (app a b)(rn g t)(app_head(Var 0))(symmetry _ _ _ e)) as transport.
     unfold inst in transport;rewrite !app_sub in transport;apply transport,ArithmeticFusedSelectedSpineStart.present.
Qed.
Definition leaf_or_app G X n D t x T o (M:derives G(ready X))(src:derives G(orig X n D t x T o)):
 derives G(Or (leaf (obs X)n D t (pi(o 0)(o 1)))(app_head t)).
Proof. exact(leaf_or_app_checked G X n D t x T o (and_left _ _ _ M) src). Qed.
Theorem at_operator G X n D Z t x T o (M:derives G(ready X))(src:derives G(orig X n D t x T o))
 (op:derives G(branch X Z t (pi(o 0)(o 1))(o 10))):
 derives G(Or (leaf (obs X)n D t (pi(o 0)(o 1)))(row X Z t (pi(o 0)(o 1))(o 10))).
Proof.
 eapply or_elim;[exact op| |apply or_right,here].
 eapply or_elim;[apply under;exact (leaf_or_app G X n D t x T o M src)|apply or_left,here|].
 apply false_elim;eapply imp_elim;[apply under,here|apply here].
Qed.
End ArithmeticFusedSelectedSpineLeaf.
Print Assumptions ArithmeticFusedSelectedSpineLeaf.at_operator.
