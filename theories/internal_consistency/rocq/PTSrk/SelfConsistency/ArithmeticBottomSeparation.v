(** EA excludes the literal Bottom among normal inhabitants of the original
    empty context in the auxiliary typing model, for arbitrary finite bounds.
    Both normality and typing are actual table facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticTypingInversion ArithmeticTypedLambdaBody ArithmeticBottomContexts ArithmeticBottomCanonicity.
Module ArithmeticBottomSeparation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticBottomContexts.ArithmeticBottomContexts.

Local Ltac field op xs i H :=
 lazymatch goal with |- derives (matrix ?r ?R ?m ?T ?h (query op ?qs)::?L) _ =>
   pose proof (argument _ r R m T h (slot op) xs qs i eq_refl (here L (matrix r R m T h (query op qs)))) as H;
   cbn [nth] in H end.
Local Ltac child j op xs H :=
 lazymatch goal with |- derives (matrix ?r ?R ?m ?T ?h ?q::?L) _ =>
   pose proof (recursive_premise _ r R m T h q j (slot op) xs ltac:(cbn;lia) eq_refl
     (here L (matrix r R m T h q))) as H end.

Local Definition atomic_branch G mode tag V W R T k t x (neq:tag_number TSort<>tag_number tag)
 (HR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
 (HT:derives G (fact T (Succ V) Typing [k;local_context mode;t;unary tag x])) :
 branch normal_atomic G V R (Succ W) T (Succ V) (query Normal [k;t]) Bot.
Proof.
 pose proof (push 2 V G _ HR) as M1;unfold raise in M1;rewrite ArithmeticCheckerFacts.model_rename in M1.
 pose proof (push 2 V G _ HM) as M2;unfold raise in M2;rewrite model_rename in M2.
 pose proof (push 2 V G _ HT) as HT';unfold raise in HT';rewrite fact_rename in HT';cbn [map] in HT';rewrite unary_rename in HT'.
 unfold branch;field Normal [Var 0;Var 1] 0 EK;field Normal [Var 0;Var 1] 1 ET.
 child 0 AtomicNormal [Var 0;Var 1] HA.
 eapply (ArithmeticBottomCanonicity.atomic_absent _ mode tag);[exact neq|apply under;exact M1|apply under;exact M2| |].
 - eapply transport;[|exact HA]. split;[exact EK|split;[exact ET|exact tt]].
 - apply under;destruct mode;exact HT'.
Defined.
Local Definition lambda_variable G V W R T k D A b x (HM:derives G (model V R (Succ W) T (Succ V)))
 (HT:derives G (fact T (Succ V) Typing [k;D;binary TLam A b;unary TVar x])) : derives G Bot.
Proof.
 eapply run;[|eapply (ArithmeticTypingInversion.typing_invert _ TLam);[exact HM|exact HT]].
 split;[|exact tt]. unfold branch.
 field Typing [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)] 3 E.
 unfold up in E;rewrite unary_rename in E;eapply (unary_distinct _ TPi TVar);[discriminate|exact E].
Defined.
Local Definition lambda_variable_branch G V W R T k D t x (HM:derives G (model V R (Succ W) T (Succ V)))
 (HT:derives G (fact T (Succ V) Typing [k;D;t;unary TVar x])) :
 branch normal_lambda G V R (Succ W) T (Succ V) (query Normal [k;t]) Bot.
Proof.
 pose proof (push 3 V G _ HM) as M;unfold raise in M;rewrite model_rename in M.
 pose proof (push 3 V G _ HT) as F;unfold raise in F;rewrite fact_rename in F;cbn [map] in F;rewrite unary_rename in F.
 unfold branch;field Normal [Var 0;binary TLam (Var 1) (Var 2)] 1 E.
 eapply lambda_variable;[apply under;exact M|].
 eapply transport;[|apply under;exact F]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|]].
 split;[apply symmetry;exact E|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition variable_absent G V W R T k t x
 (HR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
 (HN:derives G (fact T (Succ V) Normal [k;t]))
 (HT:derives G (fact T (Succ V) Typing [k;local_context true;t;unary TVar x])) : derives G Bot.
Proof.
 eapply cases;[|exact HM|exact HN].
 split;[exact (atomic_branch G true TVar V W R T k t x ltac:(discriminate) HR HM HT)|].
 split;[exact (lambda_variable_branch G V W R T k _ t x HM HT)|exact tt].
Defined.
Local Definition lambda_bottom_branch G V W R T t
 (HR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
 (HT:derives G (fact T (Succ V) Typing [Zero;atom GEmpty;t;bottom])) :
 branch normal_lambda G V R (Succ W) T (Succ V) (query Normal [Zero;t]) Bot.
Proof.
 pose proof (push 3 V G _ HR) as R';unfold raise in R';rewrite ArithmeticCheckerFacts.model_rename in R'.
 pose proof (push 3 V G _ HM) as M;unfold raise in M;rewrite model_rename in M.
 pose proof (push 3 V G _ HT) as F;unfold raise in F;rewrite fact_rename in F;cbn [map] in F.
 unfold branch;field Normal [Var 0;binary TLam (Var 1) (Var 2)] 0 EK.
 field Normal [Var 0;binary TLam (Var 1) (Var 2)] 1 ES.
 child 0 Normal [Var 0;Var 1] HAnn.
 child 1 Normal [Succ (Var 0);Var 2] Hbody.
 match goal with |-derives ?C _=>
   assert (fn:derives C (fact (up 3 T) (Succ (up 3 V)) Typing
      [Var 0;atom GEmpty;binary TLam (Var 1) (Var 2);bottom]))
 end.
 { eapply transport;[|apply under;exact F].
   split;[apply symmetry;exact EK|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (ArithmeticTypedLambdaBody.body _ _ _ _ _ _ _ _ _ sort0 variable0 (under _ _ _ M) HAnn fn) as typed_body.
 eapply variable_absent;[apply under;exact R'|apply under;exact M|exact Hbody|eapply and_right;exact typed_body].
Defined.
Definition refute G V W R T t
 (HR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
 (HN:derives G (fact T (Succ V) Normal [Zero;t]))
 (HT:derives G (fact T (Succ V) Typing [Zero;atom GEmpty;t;bottom])) : derives G Bot.
Proof.
 eapply cases;[|exact HM|exact HN].
 split;[exact (atomic_branch G false TPi V W R T Zero t (pair_term sort0 variable0)
   ltac:(discriminate) HR HM HT)|split;[exact (lambda_bottom_branch G V W R T t HR HM HT)|exact tt]].
Defined.
Definition exclusion V W R T t:=Imp (ArithmeticCheckerFacts.model W R (Succ W)) (Imp (model V R (Succ W) T (Succ V))
 (Imp (fact T (Succ V) Normal [Zero;t]) (Not (fact T (Succ V) Typing [Zero;atom GEmpty;t;bottom])))).
Definition sentence:=All (All (All (All (All (exclusion (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))).
Theorem universal : derives [] sentence.
Proof. repeat apply all_intro;unfold exclusion,Not;repeat apply imp_intro.
 eapply refute;[do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Qed.
End ArithmeticBottomSeparation.
Print Assumptions ArithmeticBottomSeparation.variable_absent.
Print Assumptions ArithmeticBottomSeparation.refute.
Print Assumptions ArithmeticBottomSeparation.universal.
