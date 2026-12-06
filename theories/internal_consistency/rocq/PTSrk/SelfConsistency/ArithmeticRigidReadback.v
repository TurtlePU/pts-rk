(** Annotations headed by a sort, variable or product have no weak head step. Recover their atomic readback directly in the original finite model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalizedInversion ArithmeticReadbackLeafSteps.
Module ArithmeticRigidReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Local Ltac arg op xs i H :=
 lazymatch goal with |- derives (matrix ?r ?R ?m ?T ?h (query op ?qs)::?L) _ =>
   pose proof (argument _ r R m T h (slot op) xs qs i eq_refl (here L (matrix r R m T h (query op qs)))) as H;
   cbn [nth] in H end.
Local Ltac child j op xs H :=
 lazymatch goal with |- derives (matrix ?r ?R ?m ?T ?h ?a::?L) _ =>
   pose proof (recursive_premise _ r R m T h a j (slot op) xs ltac:(cbn;lia) eq_refl (here L (matrix r R m T h a))) as H end.
Local Ltac transport_input F E :=
 eapply transport;[|exact F];split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Definition cases G tag V R m T h k x d u P (hneq:tag_number TLam<>tag_number tag)
 (hweak:ArithmeticNormalizedInversion.weak_cases tag=[])
 (A:branch read_atomic G V R m T h (query ReadN [k;unary tag x;d;u]) P)
 (M:derives G (model V R m T h)) (F:derives G (fact T h ReadN [k;unary tag x;d;u])) : derives G P.
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact M|exact F];split;[exact A|].
 split;[|split;[|exact tt]].
   + unfold branch;apply false_elim. arg ReadN [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] 1 E.
     unfold up in E;rewrite unary_rename in E;eapply (unary_distinct _ TLam tag);[exact hneq|exact E].
   + pose proof (push 6 V G _ M) as K;unfold raise in K;rewrite model_rename in K.
     unfold branch;apply false_elim. arg ReadN [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] 1 E.
     child 0 WeakTarget [Var 0;Var 1;Var 2;Var 5] H. unfold up in E;rewrite unary_rename in E.
     match goal with |-derives ?C _=>assert (W:derives C (fact (up 6 T) (up 6 h) WeakTarget [Var 0;unary tag (up 6 x);Var 2;Var 5])) by (transport_input H E) end.
     pose proof (ArithmeticNormalizedInversion.weak_invert _ tag _ _ _ _ _ _ _ _ _ (under _ _ _ K) W) as X.
     rewrite hweak in X;exact X.
Defined.
Definition from_atomic tag (hneq:tag_number TLam<>tag_number tag)
 (hweak:ArithmeticNormalizedInversion.weak_cases tag=[]) (I:forall G V R m T h k x d u,
 derives G (model V R m T h)->derives G (fact T h ReadA [k;unary tag x;d;u])->derives G (Eq (unary tag x) u)) :
 forall G V R m T h k x d u, derives G (model V R m T h)->derives G (fact T h ReadN [k;unary tag x;d;u])->derives G (Eq (unary tag x) u).
Proof.
 intros G V R m T h k x d u M F;eapply cases;[exact hneq|exact hweak| |exact M|exact F].
  pose proof (push 4 V G _ M) as K;unfold raise in K;rewrite model_rename in K.
   unfold branch,raise;cbn [rename_formula];rewrite unary_rename.
   arg ReadN [Var 0;Var 1;unary CVar (Var 2);Var 3] 1 E;
   arg ReadN [Var 0;Var 1;unary CVar (Var 2);Var 3] 3 Hout;
   child 0 ReadA [Var 0;Var 1;Var 2;Var 3] H. unfold up in E;rewrite unary_rename in E.
   eapply transitivity;[|exact Hout]. eapply (I _ _ _ _ _ _ (Var 0) (up 4 x) (Var 2));[apply under;exact K|transport_input H E].
Defined.

Theorem leaf G variable V R m T h k x d u (M:derives G (model V R m T h))
 (H:derives G (fact T h ReadN [k;unary (ArithmeticReadbackLeafSteps.tag variable) x;d;u])) :
 derives G (Eq (unary (ArithmeticReadbackLeafSteps.tag variable) x) u).
Proof. eapply from_atomic;[destruct variable;discriminate|destruct variable;reflexivity|intros; eapply ArithmeticReadbackLeafSteps.value;eassumption|exact M|exact H]. Qed.
End ArithmeticRigidReadback.
Print Assumptions ArithmeticRigidReadback.leaf.
