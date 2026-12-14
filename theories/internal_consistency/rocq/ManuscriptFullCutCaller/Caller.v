(** Install the six-rule application on the two full and label wires selected
    at the physical source node. The same two child keys pay for the cut. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticEquality.
From ManuscriptFullCutApplication Require Physical Write Scheduled Offered.
From SourceInduction Require Assembler.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptFullCutFunding Require Price.
From ManuscriptFundedBoard Require Board.
From ManuscriptTaggedProduct Require Rule6.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptHeightEquality Require Resources.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptSourceWrites Require ApplicationBridge ApplicationWrite.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptObservationCost Require Import BoundedWalk.

Import ListNotations ArithmeticEquality.ArithmeticEquality StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation key := ManuscriptFullCutFunding.Price.key.
Local Abbreviation kind := SubjectTags.application_case.
Local Arguments SelectedNode.raw_root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.

Section Application.
Context {G t tags c d C s T x l a b}
 (view : CaseContext.site G t tags c d C s T x l kind a b).
Let p := b 7.
Let q := b 8.
Let root := key a p q.
Context (world : Agreement.trace G t tags)
 (tree : derives G (row (t 20) (t 21) Tree [c;tj d C s T]))
 (occ : derives G (PhysicalOccurrence.occurs (t 20) (t 8) c)).

Local Lemma physical : derives G (row (t 20) (t 21) Tree [root;RuleGraph.label RuleGraph.application a]).
Proof.
 apply (two_equal _ _ _ _ _ _ _ _ (ArithmeticEquality.symmetry _ _ _ (SelectedNode.raw_root view))
   (ArithmeticEquality.symmetry _ _ _ (SelectedNode.original_judgment view)) tree).
Qed.
Local Lemma location : derives G (PhysicalOccurrence.occurs (t 20) (t 8) root).
Proof.
 pose (use := eq_subst G c root
   (PhysicalOccurrence.occurs (shift_term (t 20)) (shift_term (t 8)) (Var 0))
   (ArithmeticEquality.symmetry _ _ _ (SelectedNode.raw_root view))).
 unfold inst in use; rewrite !PhysicalOccurrence.occurs_sub, !instantiate_shift_term in use.
 exact (use occ).
Qed.
Local Lemma selected_operand : Agreement.occurrence G t tags (a 0) (a 1) (a 7) (b 11).
Proof.
 pose (entry := Agreement.entry _ _ _ world).
 pose (banks := and_left _ _ _ (and_right _ _ _ entry)).
 assert (fee : le G (Workspace.price (t 0)) (t 18)) by (do 7 eapply and_right; exact entry).
 pose (child := SelectedNode.children view 1 ltac:(cbn;lia)).
 pose (height := ManuscriptFormationHeight.Original.from_tree _ _ _ _ _ _ _ (Resources.original _ _ banks)
   (Resources.depth _ _ banks) fee child).
 pose (paid := Price.at_root G t a p q p entry physical location (reflexive _ _)).
 exact (Rule6.operand view _ _ _ q (eq_reflexivity _ _) (eq_reflexivity _ _) (eq_reflexivity _ _)
   height (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G q _) paid)).
Qed.

Variables lo hi W0 R0 V0 H0 z rank ds : term.
Context (gap : le G (Succ (Succ (Succ lo))) hi) (limit : le G hi (t 10))
 (lower : derives G (Scheduled.digit t lo W0)) (upper : derives G (Scheduled.digit t hi z))
 (raw : derives G (model W0 R0 (Succ W0))) (height : derives G (Depth.model V0 H0))
 (grow : le G V0 (Board.V W0 root))
 (formation : derives G (MeasuredRow.pack W0 R0 V0 H0
   (tj (a 0) (a 1) (binary TPi (a 4) (a 5)) (unary TSort rank)) p))
 (next : derives G (row (t 0) (t 1) Natural [ds;Succ (a 2)])).
Variables D E ac bc A B cp cq i j r X g : term.
Let v := ApplicationBridge.registers a b D E ac bc A B cp cq i j r.
Context (family : FormationChoice.selected G t tags ds (binary GExtend (a 1) (a 4)) (a 5) B j).
Variables S J Y N W R V H L K : term.
Context (dst : derives G (model W R (Succ W)))
 (small : derives G (TypingProgram.model S (t 1) (Succ (t 0)) J))
 (six : derives G (TypingProgram.model V R (Succ W) H))
 (saved : derives G (CertificateLabels.model Y N)) (labels : derives G (CertificateLabels.model L K))
 (qw : le G (t 0) W) (sw : le G S W) (yw : le G Y W)
 (vf : le G (PhysicalWrites.width W) V) (lf : le G (PhysicalWrites.width W) L)
 (room : le G (ArithmeticTermTowerBounds.iterate 153 S) W)
 (operator : derives G (ApplicationWrite.fn Y N S J v (b 10)))
 (operand : derives G (ApplicationWrite.arg Y N S J v (b 12)))
 (grades : derives G (ApplicationWrite.grades (t 0) (t 1) v)).

Local Lemma result_at_registers (chosen : FormationChoice.selected G t tags d C T X g) :
 FormationChoice.selected G t tags (a 0) (a 1) (a 8) X g.
Proof.
 pose (fields := CaseContext.fields view).
 exact (Rule6.select_at _ _ _ _ _ _ _ _ _ _ _ _ chosen
   (ArithmeticEquality.symmetry _ _ _ (fst fields))
   (ArithmeticEquality.symmetry _ _ _ (fst (snd fields)))
   (ArithmeticEquality.symmetry _ _ _ (snd (snd (snd fields)))) (eq_reflexivity _ _)).
Qed.

Theorem at_choice (chosen : FormationChoice.selected G t tags d C T X g) :
 derives G (And (ApplicationWrite.cut W R v X)
   (CertificateLabels.paired L K V H (a 2) D E (ApplicationWrite.proof v) x l X g)).
Proof.
 pose (entry := Agreement.entry _ _ _ world).
 pose (banks := and_left _ _ _ (and_right _ _ _ entry)).
 pose (result := Physical.from_tree G t tags a p q rank lo hi W0 R0 V0 H0 z (b 11) B j X g ds (a 2)
   world (and_left _ _ _ (and_left _ _ _ entry)) physical location gap limit lower upper raw height grow
   formation (CaseContext.number _ _ _ _ _ (SelectedNode.premises view)) next selected_operand family (result_at_registers chosen)).
 exact (Write.at_root view D E ac bc A B cp cq i j r X g (t 0) (t 1) S J Y N W R V H L K
   world dst small six saved labels qw sw yw vf lf room operator operand grades (Resources.original _ _ banks) result).
Qed.
(** Read the operator regularity packet from slot zero of the original
    two-child ticket. Slot one is the operand used in the paired write. *)
Theorem from_ticket extra
 (ticket : derives G (Assembler.ticket 2 2442 (Trace.template extra) (t 20) (t 21) z
   (codes [p;q]) (RuleGraph.kids RuleGraph.application a) W0))
 (chosen : FormationChoice.selected G t tags d C T X g) :
 derives G (And (ApplicationWrite.cut W R v X)
   (CertificateLabels.paired L K V H (a 2) D E (ApplicationWrite.proof v) x l X g)).
Proof.
 pose (entry := Agreement.entry _ _ _ world).
 pose (banks := and_left _ _ _ (and_right _ _ _ entry)).
 pose (result := Offered.from_ticket G t tags a p q lo hi W0 z (b 11) B j X g ds (a 2)
   world (and_left _ _ _ (and_left _ _ _ entry)) physical location gap limit lower upper
   (CaseContext.number _ _ _ _ _ (SelectedNode.premises view)) next selected_operand family
   (result_at_registers chosen) extra ticket).
 exact (Write.at_root view D E ac bc A B cp cq i j r X g (t 0) (t 1) S J Y N W R V H L K
   world dst small six saved labels qw sw yw vf lf room operator operand grades (Resources.original _ _ banks) result).
Qed.
End Application.
Print Assumptions at_choice.
Print Assumptions from_ticket.
