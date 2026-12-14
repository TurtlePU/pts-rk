(** Root-grade preservation in every guard-certified raw substitution.
    A selected root variable takes the actual replacement's grade, which
    the lexical observation equates with its old stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticSelectedStampProgram ArithmeticSelectedStampViews
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedGradeFunctionality ArithmeticRankStampShiftFrame
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticFusedSymbolicCopyGrade ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicGuardedCopyGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation var:=(unary TVar).
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation raw:=ArithmeticCheckerFacts.model. Local Abbreviation mark_at:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation sm:=ArithmeticSelectedStampProgram.model. Local Abbreviation leaf:=ArithmeticRankedRedexProgram.Leaf.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition variable G p q box V Z W R k x l d n g h c b m t a e N v flag
 (P:derives G (model_at p))(X:derives G (entry p d n x l g h))
 (Q:derives G (model_at q))(O:derives G (entry q e N t a v flag))
 (M:derives G (models box))(CP:derives G (move box k x l (var c) b t a))
 (RM:derives G (raw W R (Succ W)))(SM:derives G (sm V R (Succ W) Z))(S:derives G (mark_at Z V m k (var c) b g)):derives G (Eq b v).
Proof.
 eapply (ArithmeticOccurrenceVariableAction.copy G box k x l c b t a);[exact M|exact CP|].
 intros J f mv.
 pose (dm:=ArithmeticRankedOccurrenceInduction.lift_model G q J f mv Q).
 pose proof (mv _ O) as out;unfold entry in out;rewrite ArithmeticRankedRedexProgram.fact_rename in out.
 split.
 - intros y raw0 lab;pose (s:=fun i:nat=>match i with 2=>y|_=>rn f b end).
   eapply (ArithmeticRankedGradeFunctionality.against J (ren f q)(rn f e)(rn f N)(rn f t)(rn f a)(rn f v)(rn f flag)(leaf true) s);
   [exact dm|exact out|apply symmetry;exact raw0|apply symmetry;exact lab].
 - intros num eq label;pose proof (mv _ RM) as raw0;rewrite ArithmeticCheckerFacts.model_rename in raw0.
   pose proof (mv _ (and_left _ _ _ M)) as rb;rewrite ArithmeticCheckerFacts.model_rename in rb.
   pose proof (mv _ SM) as selm;rewrite ArithmeticSelectedStampProgram.model_rename in selm.
   pose proof (mv _ S) as sel;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticArgumentPruning.unary_rename in sel.
   pose (comp:=ArithmeticSelectedStampViews.variable_across J (rn f V)(rn f Z)(rn f W)(rn f R)(rn f(box 0))(rn f(box 1))(rn f m)(rn f k)(rn f c)(rn f b)(rn f g) raw0 rb selm sel num).
   pose proof (mv _ X) as old;unfold entry in old;rewrite ArithmeticRankedRedexProgram.fact_rename in old.
   cbn [rename_formula];eapply transitivity;[exact comp|].
   eapply (ArithmeticRankedGradeFunctionality.unique J (ren f p)(ren f q)(rn f d)(rn f n)(rn f e)(rn f N)(rn f x)(rn f l)(rn f g)(rn f h)(rn f v)(rn f flag));
   [exact (ArithmeticRankedOccurrenceInduction.lift_model G p J f mv P)|exact dm|exact old|].
   eapply ArithmeticFactTransport.transport;[|exact out];fields.
Qed.
Theorem copy G s oldcap n t a v flag p xcap nx x l g h q cap N u b grade hf box k V Z W R m
 (T:derives G (model_at s))(F:derives G (entry s oldcap n t a v flag))
 (P:derives G (model_at p))(X:derives G (entry p xcap nx x l g h))(Q:derives G (model_at q))(O:derives G (entry q cap N u b grade hf))
 (M:derives G (models box))(CP:derives G (move box k x l t a u b))
 (RM:derives G (raw W R (Succ W)))(SM:derives G (sm V R (Succ W) Z))(A:derives G (mark_at Z V m k t a g)):derives G (Eq v grade).
Proof.
 eapply (invert G s oldcap n t a v flag);[exact T|exact F|].
 intros J f mv c s0 B ed en et el eg eh tests kids.
 pose (dm:=ArithmeticRankedOccurrenceInduction.lift_model G q J f mv Q).
 pose proof (mv _ O) as out;unfold entry in out;rewrite ArithmeticRankedRedexProgram.fact_rename in out.
 pose proof (mv _ M) as bx;rewrite ArithmeticOccurrenceCopyDescent.models_ren in bx.
 pose proof (mv _ CP) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
 assert (action:derives J (move (ren f box)(rn f k)(rn f x)(rn f l)(source c s0)(stamp c s0)(rn f u)(rn f b))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cp]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cp]];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
 cbn [rename_formula];eapply transitivity;[apply symmetry;exact eg|].
 destruct c as [[]|[]|[]].
 - pose proof (mv _ RM) as rm;rewrite ArithmeticCheckerFacts.model_rename in rm.
   pose proof (mv _ SM) as sm0;rewrite ArithmeticSelectedStampProgram.model_rename in sm0.
   pose proof (mv _ A) as sel;rewrite ArithmeticSelectedStampProgram.selected_rename in sel.
   pose proof (mv _ X) as repl;unfold entry in repl;rewrite ArithmeticRankedRedexProgram.fact_rename in repl.
   eapply (variable J (ren f p)(ren f q)(ren f box)(rn f V)(rn f Z)(rn f W)(rn f R)(rn f k)(rn f x)(rn f l)(rn f xcap)(rn f nx)(rn f g)(rn f h)(s0 2)(s0 3)(rn f m)(rn f u)(rn f b)(rn f cap)(rn f N)(rn f grade)(rn f hf));
   [exact (ArithmeticRankedOccurrenceInduction.lift_model G p J f mv P)|exact repl|exact dm|exact out|exact bx|exact action|exact rm|exact sm0|].
   eapply ArithmeticFactTransport.transport;[|exact sel];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
 - eapply (ArithmeticFusedSymbolicCopyGrade.sort_copy J (ren f q));[exact dm|exact out|exact bx|exact action].
 - eapply (ArithmeticFusedSymbolicCopyGrade.node_copy J (ren f q) _ _ _ _ _ _ ArithmeticBinaryConstructors.LamNode);[exact dm|exact out|exact bx|exact action].
 - eapply (ArithmeticFusedSymbolicCopyGrade.node_copy J (ren f q) _ _ _ _ _ _ ArithmeticBinaryConstructors.PiNode _ _ _ _ Zero);[exact dm|exact out|exact bx|exact action].
 - eapply (ArithmeticFusedSymbolicCopyGrade.node_copy J (ren f q) _ _ _ _ _ _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ Zero);[exact dm|exact out|exact bx|exact action].
 - eapply (ArithmeticFusedSymbolicCopyGrade.node_copy J (ren f q) _ _ _ _ _ _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ Zero);[exact dm|exact out|exact bx|exact action].
Qed.
End ArithmeticFusedSymbolicGuardedCopyGrade.
Print Assumptions ArithmeticFusedSymbolicGuardedCopyGrade.copy.
