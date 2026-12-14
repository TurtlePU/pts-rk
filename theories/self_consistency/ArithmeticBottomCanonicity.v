(** Terminal separation in elementary arithmetic for the normalized typing
    and normal-form tables. An atomic head in either Bottom context cannot
    have a product or variable type. The application case follows the actual
    function premise at a strictly smaller subject code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalInversion ArithmeticNormalViews ArithmeticBottomContexts
 ArithmeticBottomInduction.
Module ArithmeticBottomCanonicity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticBottomContexts.ArithmeticBottomContexts ArithmeticBottomInduction.ArithmeticBottomInduction.

Local Ltac field xs i H :=
 lazymatch goal with |-derives (matrix ?r ?R ?m ?T ?h (query Typing ?qs)::?L) _ =>
   pose proof (argument _ r R m T h (slot Typing) xs qs i eq_refl (here L (matrix r R m T h (query Typing qs)))) as H;
   cbn [nth] in H end.

Local Definition sort_branch G V W R T k D t tag x (neq:tag_number TSort<>tag_number tag) :
 branch typing_sort G V R (Succ W) T (Succ V) (query Typing [k;D;t;unary tag x]) Bot.
Proof.
 unfold branch. field [Var 0;Var 1;unary TSort (Var 2);sort0] 3 E.
 unfold up in E;rewrite unary_rename in E;eapply unary_distinct;[exact neq|exact E].
Defined.
Local Definition product_branch G V W R T k D t tag x (neq:tag_number TSort<>tag_number tag) :
 branch typing_product G V R (Succ W) T (Succ V) (query Typing [k;D;t;unary tag x]) Bot.
Proof.
 unfold branch. field [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)] 3 E.
 unfold up in E;rewrite unary_rename in E;eapply unary_distinct;[exact neq|exact E].
Defined.
Local Definition variable_branch G mode V W R T k t tag x (neq:tag_number TSort<>tag_number tag)
 (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) :
 branch typing_variable G V R (Succ W) T (Succ V) (query Typing [k;local_context mode;t;unary tag x]) Bot.
Proof.
 pose proof (push 5 V G _ HL) as M;unfold raise in M;rewrite ArithmeticCheckerFacts.model_rename in M.
 unfold branch. field [Var 0;Var 1;unary TVar (Var 2);Var 4] 1 ED.
 field [Var 0;Var 1;unary TVar (Var 2);Var 4] 3 ET.
 unfold up in ET;rewrite unary_rename in ET.
 match goal with |-derives ?C _=>
   pose proof (external_premise C typing_variable R (Succ W) T (Succ V)
    (query Typing [k;local_context mode;t;unary tag x]) 1 Lookup [Var 1;Var 3;Var 4]
    ltac:(cbn;lia) eq_refl (here _ _)) as L;
   assert (H:derives C (ArithmeticCheckerFacts.fact (up 5 R) (Succ (up 5 W)) Lookup
     [local_context mode;Var 3;Var 4]))
 end.
 { eapply transport;[|exact L]. split;[destruct mode;exact ED|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]. }
 pose proof (lookup_sort _ mode _ _ _ _ (under _ _ _ M) H) as E.
 eapply unary_distinct;[exact neq|]. eapply transitivity;[apply symmetry;exact E|exact ET].
Defined.
Local Definition lambda_branch G V W R T k D t A
 (HM:derives G (model V R (Succ W) T (Succ V))) (HA:derives G (fact T (Succ V) AtomicNormal [k;t])) :
 branch typing_lambda G V R (Succ W) T (Succ V) (query Typing [k;D;t;A]) Bot.
Proof.
 pose proof (push 11 V G _ HM) as M;unfold raise in M;rewrite model_rename in M.
 pose proof (push 11 V G _ HA) as N;unfold raise in N;rewrite fact_rename in N;cbn [map] in N.
 unfold branch. field [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)] 2 E.
 eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact M|].
 eapply transport;[|apply under;exact N]. split;[apply eq_reflexivity|split;[apply symmetry;exact E|exact tt]].
Defined.
Local Definition application_branch G mode V W R T k t A
 (HM:derives G (model V R (Succ W) T (Succ V))) (HA:derives G (fact T (Succ V) AtomicNormal [k;t]))
 (HP:derives G (before (property mode V T k) t)) :
 branch typing_application G V R (Succ W) T (Succ V) (query Typing [k;local_context mode;t;A]) Bot.
Proof.
 pose proof (push 15 V G _ HM) as M;unfold raise in M;rewrite model_rename in M.
 pose proof (push 15 V G _ HA) as N;unfold raise in N;rewrite fact_rename in N;cbn [map] in N.
 pose proof (push 15 V G _ HP) as Prior;unfold raise in Prior;rewrite before_rename,property_rename in Prior.
 unfold branch.
 field [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6] 0 EK.
 field [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6] 1 ED.
 field [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6] 2 ET.
 match goal with |-derives ?C _=>
   assert (AN:derives C (fact (up 15 T) (Succ (up 15 V)) AtomicNormal
     [up 15 k;binary TApp (Var 2) (Var 3)]));
   [eapply transport;[|apply under;exact N];split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]]|];
   pose proof (ArithmeticNormalViews.node_children C AppNode (up 15 V) (up 15 R) (Succ (up 15 W))
     (up 15 T) (Succ (up 15 V)) (up 15 k) (Var 2) (Var 3) (under _ _ _ M) AN) as NC;
   pose proof (recursive_premise C typing_application R (Succ W) T (Succ V)
     (query Typing [k;local_context mode;t;A]) 0 (slot Typing) [Var 0;Var 1;Var 2;binary TPi (Var 4) (Var 5)]
     ltac:(cbn;lia) eq_refl (here _ _)) as HF;
   assert (smaller:derives C (Le (Succ (Var 2)) (up 15 t))) by
     (eapply right_equality;[exact ET|apply first_bound]);
   pose proof (use_row C _ _ _ (under _ _ _ Prior) smaller) as row
 end.
 rewrite instantiate in row.
 eapply (use_at _ mode _ _ _ _ (pair_term (Var 4) (Var 5)));[exact row|eapply and_left;exact NC|].
 eapply transport;[|exact HF]. split;[exact EK|split;[destruct mode;exact ED|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.

Definition step G mode tag V W R T k t x (neq:tag_number TSort<>tag_number tag)
 (HR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
 (HP:derives G (before (property mode V T k) t))
 (HN:derives G (fact T (Succ V) AtomicNormal [k;t]))
 (HT:derives G (fact T (Succ V) Typing [k;local_context mode;t;unary tag x])) : derives G Bot.
Proof.
 eapply cases;[|exact HM|exact HT].
 split;[apply sort_branch,neq|split;[apply (variable_branch _ mode);assumption|]].
 split;[apply product_branch,neq|split;[apply lambda_branch;assumption|]].
 split;[apply (application_branch _ mode);assumption|exact tt].
Defined.

Definition at_step G mode V W R T k t (HR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (HM:derives G (model V R (Succ W) T (Succ V))) (HP:derives G (before (property mode V T k) t)) :
 derives G (at_subject mode V T k t).
Proof.
 pose proof (push 1 V G _ HR) as R';unfold raise in R';rewrite ArithmeticCheckerFacts.model_rename in R'.
 pose proof (push 1 V G _ HM) as M;unfold raise in M;rewrite model_rename in M.
 pose proof (push 1 V G _ HP) as P;unfold raise in P;rewrite before_rename,property_rename in P.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (step _ mode TPi);[discriminate|relax R'|relax M|relax P|apply under,here|apply here].
Defined.
Definition all_products G mode V W R T k (HR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (HM:derives G (model V R (Succ W) T (Succ V))) : derives G (All (property mode V T k)).
Proof.
 apply course_of_values;[apply bounded_property|].
 pose proof (renaming _ _ S HR) as R';rewrite ArithmeticCheckerFacts.model_rename in R'.
 pose proof (renaming _ _ S HM) as M;rewrite model_rename in M.
 apply all_intro,imp_intro; eapply at_step;[apply under;exact R'|apply under;exact M|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property mode V T k)) end.
 apply here.
Defined.
Definition atomic_absent G mode tag V W R T k t x (neq:tag_number TSort<>tag_number tag)
 (HR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
 (HN:derives G (fact T (Succ V) AtomicNormal [k;t]))
 (HT:derives G (fact T (Succ V) Typing [k;local_context mode;t;unary tag x])) : derives G Bot.
Proof.
 eapply (step _ mode tag);[exact neq|exact HR|exact HM| |exact HN|exact HT].
 pose proof (fresh_all G _ (all_products G mode V W R T k HR HM)) as ALL.
 apply all_intro,imp_intro,imp_intro;relax ALL.
Defined.
End ArithmeticBottomCanonicity.
Print Assumptions ArithmeticBottomCanonicity.all_products.
Print Assumptions ArithmeticBottomCanonicity.atomic_absent.
