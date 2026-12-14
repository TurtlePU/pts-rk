From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction StructuralCodes ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticGreedyWalkBudget ArithmeticGreedyWalkSyntax ArithmeticGreedyWalkCombine ArithmeticGreedyWalkGraft ArithmeticGreedyWalkWitness ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation ArithmeticOriginalStepProgram ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticDigitBounds ArithmeticShiftNodeEnvelopes ArithmeticCallEnvelope ArithmeticReplacementCodeBudget ArithmeticExponentLaws ArithmeticSuccessorDeductions ArithmeticFusedZeroFrameWitnesses ArithmeticFactTransport.
Module ArithmeticGreedyWalkNode.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticGreedyWalkBudget.ArithmeticGreedyWalkBudget ArithmeticGreedyWalkWitness.ArithmeticGreedyWalkWitness.
Local Abbreviation bin q:=(binary (tag q)).
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation det:=ArithmeticParallelPassViewSyntax.details.
Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation one:=(Succ Zero).
Record data G (p s:nat->term) q:Type:=Data {
 root:derives G (obs p (s 0) (bin q (s 1) (s 2)) (s 3));
 parts:derives G (det p q (s 0) (s 1) (s 2) (s 3) (s 4) (s 5));
 model:derives G (original p (bin q (s 1) (s 2)) (s 6))}.
Arguments root {G p s q} _. Arguments parts {G p s q} _. Arguments model {G p s q} _.
Definition moved G p s q K f (m:mv G K f) (F:data G p s q):data K (ren f p) (ren f s) q.
Proof. destruct F as [O D M];constructor;[pose proof (m _ O) as z;rewrite ArithmeticParallelPassObservation.obs_rename,binary_rename in z;exact z|pose proof (m _ D) as z;rewrite ArithmeticParallelPassViewSyntax.details_rename in z;exact z|pose proof (m _ M) as z;rewrite original_rename,binary_rename in z;exact z]. Defined.
Local Ltac split_bounds T P s q:=
 let o:=fresh "o" in let d:=fresh "d" in let l:=fresh "l" in let r:=fresh "r" in pose proof (root T) as o;pose proof (parts T) as d;pose proof (and_left _ _ _ d) as l;pose proof (and_left _ _ _ (and_right _ _ _ d)) as r;
 pose proof (ArithmeticParallelPassViewSyntax.field _ P _ _ _ 0 o) as bn;
 pose proof (ArithmeticParallelPassViewSyntax.field _ P _ _ _ 1 o) as bt;
 pose proof (ArithmeticParallelPassViewSyntax.field _ P _ _ _ 2 o) as bv;
 pose proof (ArithmeticParallelPassViewSyntax.field _ P _ _ _ 2 l) as bx;
 pose proof (ArithmeticParallelPassViewSyntax.field _ P _ _ _ 2 r) as by0;
 cbn [nth] in bn,bt,bv,bx,by0.
Definition terminal p (s:nat->term) q:=walk (width p (bin q (s 1) (s 2))) (s 6) (s 0) (bin q (s 4) (s 5)) (s 3) one.
Lemma terminal_rename p s q f:rename_formula f (terminal p s q)=terminal (ren f p) (ren f s) q. Proof. unfold terminal;rewrite ArithmeticNormalHistorySyntax.result_rename,width_rename,!binary_rename;reflexivity. Qed.
Definition contract G p s ann b (F:data G p s AppNode) (E:derives G (Eq (s 4) (binary TLam ann b))) (Sub:derives G (ArithmeticParallelPassViewSyntax.contracted p b (s 5) (s 3))):derives G (terminal p s AppNode).
Proof.
 split_bounds F p s AppNode.
 pose (V:=radius p);pose (a:=s 1);pose (t:=bin AppNode a (s 2));pose (W:=region V t).
 pose proof (small G V a) as sm.
 pose proof (transitive _ _ _ _ sm (ArithmeticReplacementCodeBudget.input_lower G Zero (price V a))) as large.
 pose proof (padded _ _ _ sm (member G V a _ (left_equality _ _ _ _ E bx))) as lam.
 pose proof (padded _ _ _ sm (member G V a _ by0)) as arg.
 pose proof (padded _ _ _ sm (member G V a _ bv)) as dst.
 assert (B:derives G (Le (ArithmeticOriginalStepProgram.query (s 0) (binary TApp (binary TLam ann b) (s 5)) (s 3)) W)).
 {eapply (room G V a t _ _ _ (first_bound _ _ _ _) (member G V a _ bn));[exact (mixed G _ AppNode _ _ large lam arg)|eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.level_increases|exact dst]]. }
 pose proof (ArithmeticOriginalStepProgram.beta G W (p 1) (Succ(p 2)) (s 6) (s 0) ann b (s 5) (s 3) (model F) Sub B) as step.
 assert (cost:derives G (Le one W)) by (eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticExponentLaws.lower]).
 eapply ArithmeticNormalHistoryConstructors.equal_start;[apply binary_equal;[apply symmetry;exact E|apply eq_reflexivity]|].
 eapply (ArithmeticNormalHistoryConstructors.prepend _ W (s 6) (s 0) _ (s 3) (s 3) one Zero);[exact cost|apply eq_reflexivity|exact step|apply ArithmeticNormalHistoryConstructors.stopped;[apply eq_reflexivity|exact (member G V t _ bv)]].
Defined.
Definition end_step G p s q (F:data G p s q):derives G (terminal p s q).
Proof.
 split_bounds F p s q;pose proof (and_right _ _ _ (and_right _ _ _ (parts F))) as end0.
 destruct q;[| |eapply or_elim;[exact end0| |]].
 - eapply ArithmeticNormalHistoryConstructors.stopped;[apply symmetry;exact end0|eapply member;exact bv].
 - eapply ArithmeticNormalHistoryConstructors.stopped;[apply symmetry;exact end0|eapply member;exact bv].
 - eapply ArithmeticNormalHistoryConstructors.stopped;[apply symmetry;eapply and_right;apply here|apply under;eapply member;exact bv].
 - eapply (eliminate 2 (radius p));[|apply here];unfold raise;rewrite terminal_rename.
   match goal with |-derives (?A::?C) _=>assert (m:mv G (A::C) (fun i=>2+i)) by (intros x h;apply under;apply push;apply under;exact h) end.
   eapply (contract _ (ren (fun i=>2+i) p) (ren (fun i=>2+i) s) (Var 1) (Var 0));[exact (moved _ _ _ _ _ _ m F)|eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition counts G q a b:derives G (Le (Add (Add one b) a) (bin q a b)).
Proof.
 eapply left_equality with (s:=Succ(Add a b)).
 - apply symmetry;eapply transitivity;[apply addition_left;eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,ArithmeticAdditionOrder.left_zero]|];eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,ArithmeticAdditionOrder.commutative].
 - apply ArithmeticCallBounds.forget_successor,ArithmeticShiftNodeEnvelopes.node_sum.
Defined.
Definition assembled G p s q A B (F:data G p s q) (LA:derives G (original p (s 1) A)) (LW:derives G (traveled p (s 0) (s 1) (s 4) A))
 (RA:derives G (original p (s 2) B)) (RW:derives G (traveled p (next q (s 0)) (s 2) (s 5) B)):derives G (traveled p (s 0) (bin q (s 1) (s 2)) (s 3) (s 6)).
Proof.
 split_bounds F p s q;pose (V:=radius p);pose (t:=bin q (s 1) (s 2)).
 pose proof (counts G q (s 1) (s 2)) as cost;pose proof (transitive _ _ _ _ cost (member G V t _ bt)) as total.
 pose proof (ArithmeticGreedyWalkGraft.graft G V t (s 2) q false (p 1) (Succ(p 2)) B (s 6) (s 0) (s 4) (s 2) (s 5) (s 3) one (second_bound _ _ _ _) bn bx RA (model F) RW (end_step G p s q F)) as right.
 assert (room0:derives G (Le (Add one (s 2)) (region V t))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact total]).
 specialize (right room0).
 eapply ArithmeticGreedyWalkCombine.enlarge;[exact cost|].
 eapply (ArithmeticGreedyWalkGraft.graft G V t (s 1) q true (p 1) (Succ(p 2)) A (s 6) (s 0) (s 2) (s 1) (s 4) (s 3) (Add one (s 2)));[apply first_bound|exact bn|eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact bt]|exact LA|exact (model F)|exact LW|exact right|exact total].
Defined.
End ArithmeticGreedyWalkNode.
Print Assumptions ArithmeticGreedyWalkNode.assembled.
