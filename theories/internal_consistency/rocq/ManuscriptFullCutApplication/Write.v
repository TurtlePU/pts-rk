(** Install the replayed substitution at the original six-rule occurrence. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptFormedBinder Require Agreement Writer.
From ManuscriptSourceWrites Require FormationWrite ApplicationWrite ApplicationBridge.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.

Section Application.
Context {G t tags c d C s T x l a b}
 (view:CaseContext.site G t tags c d C s T x l SubjectTags.application_case a b).
Variables D E ac bc A B cp cq i j r X g:term.
Let v:=ApplicationBridge.registers a b D E ac bc A B cp cq i j r.
Definition result W R V H L K:=And(ApplicationWrite.cut W R v X)
 (CertificateLabels.paired L K V H(a 2)D E(ApplicationWrite.proof v)x l X g).

Theorem at_root M P S J Y N W R V H L K (world:Agreement.trace G t tags)
 (dst:derives G(model W R(Succ W)))(small:derives G(TypingProgram.model S(t 1)(Succ(t 0))J))
 (six:derives G(TypingProgram.model V R(Succ W)H))(saved:derives G(CertificateLabels.model Y N))
 (labels:derives G(CertificateLabels.model L K))
 (qw:le G(t 0)W)(sw:le G S W)(yw:le G Y W)
 (vf:le G(PhysicalWrites.width W)V)(lf:le G(PhysicalWrites.width W)L)
 (room:le G(ArithmeticTermTowerBounds.iterate 153 S)W)
 (operator:derives G(ApplicationWrite.fn Y N S J v(b 10)))
 (operand:derives G(ApplicationWrite.arg Y N S J v(b 12)))
 (grades:derives G(ApplicationWrite.grades(t 0)(t 1)v))
 (observer:derives G(model M P(Succ M)))(at_choice:derives G(And(ApplicationWrite.cut M P v X)(Eq j g))):
 derives G(result W R V H L K).
Proof.
 pose(orig:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(sub:=Writer.receive G _ _ S J Y N v(b 10)(b 12)W R M P X orig small operator operand dst room observer(and_left _ _ _ at_choice)).
 pose(pair:=ApplicationWrite.from_cut G _ _ S J Y N W R V H L K v(b 10)(b 12)X orig dst small six saved labels
   qw sw yw vf lf operator operand grades sub).
 apply and_intro;[exact sub|].
 exact(FormationWrite.at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_right _ _ _ at_choice)
  (ApplicationBridge.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.full view)(SelectedNode.labels view)pair)).
Qed.
End Application.
Print Assumptions at_root.
