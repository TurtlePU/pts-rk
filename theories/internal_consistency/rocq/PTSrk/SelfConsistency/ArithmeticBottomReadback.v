(** A readback of the actual closed Bottom classifier returns Bottom, in
    every finite normalized checker model admitting that readback. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalizedInversion ArithmeticReadbackLeafSteps ArithmeticBottomContexts ArithmeticBottomSeparation ArithmeticRigidReadback.
Module ArithmeticBottomReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticBottomContexts.ArithmeticBottomContexts.
Inductive part:=Domain|Body|Product.
Definition tag q:=match q with Domain=>TSort|Body=>TVar|Product=>TPi end.
Definition field q:=match q with Product=>pair_term sort0 variable0|_=>nc 0 end.
Definition code q:=unary (tag q) (field q).
Definition fixed op q:=forall G V R m T h k d u,derives G (model V R m T h)->
 derives G (fact T h op [k;code q;d;u])->derives G (Eq (code q) u).
Lemma code_rename q f : rename_term f (code q)=code q.
Proof. destruct q;reflexivity. Qed.
Local Ltac arg op xs i H :=
 lazymatch goal with |- derives (matrix ?r ?R ?m ?T ?h (query op ?qs)::?L) _ =>
   pose proof (argument _ r R m T h (slot op) xs qs i eq_refl (here L (matrix r R m T h (query op qs)))) as H;
   cbn [nth] in H end.
Local Ltac child j op xs H :=
 lazymatch goal with |- derives (matrix ?r ?R ?m ?T ?h ?a::?L) _ =>
   pose proof (recursive_premise _ r R m T h a j (slot op) xs ltac:(cbn;lia) eq_refl (here L (matrix r R m T h a))) as H end.
Local Ltac transport_input F E :=
 eapply transport;[|exact F];split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Definition normal_fixed q (I:fixed ReadA q) : fixed ReadN q.
Proof.
 intros G V R m T h k d u M F.
 eapply (ArithmeticRigidReadback.cases _ (tag q));[destruct q;discriminate|destruct q;reflexivity| |exact M|exact F].
 pose proof (push 4 V G _ M) as K;unfold raise in K;rewrite model_rename in K.
   unfold branch,raise;cbn [rename_formula];rewrite code_rename.
   arg ReadN [Var 0;Var 1;unary CVar (Var 2);Var 3] 1 E;
   arg ReadN [Var 0;Var 1;unary CVar (Var 2);Var 3] 3 Hout;
   child 0 ReadA [Var 0;Var 1;Var 2;Var 3] H. fold (code q) in E;unfold up in E;rewrite code_rename in E.
   eapply transitivity;[|exact Hout]. eapply (I _ _ _ _ _ _ (Var 0) (Var 2));[apply under;exact K|transport_input H E].
Defined.
Local Definition leaf (variable:bool) : fixed ReadN (if variable then Body else Domain).
Proof. apply normal_fixed;intros G V R m T h k d u M F;destruct variable;
 [exact (ArithmeticReadbackLeafSteps.value G true V R m T h k (nc 0) d u M F)|
 exact (ArithmeticReadbackLeafSteps.value G false V R m T h k (nc 0) d u M F)]. Defined.
Definition classifier : fixed ReadN Product.
Proof.
 apply normal_fixed;intros G V R m T h k d u M F.
 eapply run;[|exact (ArithmeticNormalizedInversion.atomic_invert G TPi V R m T h k (pair_term sort0 variable0) d u M F)].
 split;[|exact tt]. pose proof (push 7 V G _ M) as K;unfold raise in K;rewrite model_rename in K.
 unfold branch,raise;cbn [rename_formula].
 arg ReadA [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] 1 E;
 arg ReadA [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] 3 Hout.
 child 0 ReadN [Var 0;Var 1;Var 3;Var 5] A;child 1 ReadN [Succ (Var 0);Var 2;Var 4;Var 6] B.
 rewrite code_rename;change (code Product) with (binary TPi sort0 variable0);eapply transitivity;[|exact Hout];apply binary_equal.
 - eapply (leaf false _ _ _ _ _ _ (Var 0) (Var 3));[apply under;exact K|].
   eapply transport;[|exact A];split;[apply eq_reflexivity|split;[eapply binary_first;exact E|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply (leaf true _ _ _ _ _ _ (Succ (Var 0)) (Var 4));[apply under;exact K|].
   eapply transport;[|exact B];split;[apply eq_reflexivity|split;[eapply binary_second;exact E|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition refute G V W R T v d N (M:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (K:derives G (model V R (Succ W) T (Succ V))) (F:derives G (fact T (Succ V) ReadN [Zero;bottom;d;N]))
 (HN:derives G (fact T (Succ V) Normal [Zero;v])) (HT:derives G (fact T (Succ V) Typing [Zero;atom GEmpty;v;N])) : derives G Bot.
Proof.
 eapply ArithmeticBottomSeparation.refute;[exact M|exact K|exact HN|].
 eapply transport;[|exact HT];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]]].
 apply symmetry;exact (classifier _ _ _ _ _ _ _ _ _ K F).
Defined.
End ArithmeticBottomReadback.
Print Assumptions ArithmeticBottomReadback.classifier.
Print Assumptions ArithmeticBottomReadback.refute.
