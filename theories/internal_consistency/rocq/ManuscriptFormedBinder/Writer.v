(** Write at the receiving application occurrence using a dependent cut
    constructed in an independent original table. *)
From Stdlib Require Import List.
From ManuscriptFormedBinder Require Scopes.
From ManuscriptSourceWrites Require ApplicationBridge ApplicationWrite.
From ManuscriptSourceTyping Require PhysicalWrites Faithful.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptErasureSubstitute Require RawAnswer.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution ArithmeticSubstitutionModelRecovery
 ArithmeticTermTowerBounds ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation rn := rename_term.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.

Theorem recover G W R M P k u b x
 (dst:derives G(raw W R))(donor:derives G(raw M P))
 (graph:derives G(ArithmeticExistingRawSubstitution.result W R k u b))
 (chosen:derives G(row M P Substitute[k;u;b;x])):
 derives G(row W R Substitute[k;u;b;x]).
Proof.
 eapply(RawAnswer.with_output _ _ _ _ _ _ _ graph);intros I f y move bound sub.
 pose proof(move _ dst)as target;pose proof(move _ donor)as foreign;rewrite model_rename in target,foreign.
 pose proof(move _ chosen)as original;rewrite fact_rename in original.
 pose(same:=ArithmeticSubstitutionModelRecovery.cross_unique _ _ _ _ _ _ _ _ _ _ target foreign sub original).
 rewrite fact_rename.
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact same|exact sub].
Qed.

Theorem receive G Q O S H L K (a:env) hf hu W R M P X
 (source:derives G(raw Q O))(six:derives G(TypingProgram.model S O(Succ Q)H))
 (operator:derives G(ApplicationWrite.fn L K S H a hf))
 (operand:derives G(ApplicationWrite.arg L K S H a hu))
 (dst:derives G(raw W R))(room:derives G(Le(ArithmeticTermTowerBounds.iterate 153 S)W))
 (donor:derives G(raw M P))(chosen:derives G(ApplicationWrite.cut M P a X)):
 derives G(ApplicationWrite.cut W R a X).
Proof.
 exact(recover G W R M P Zero (a 8)(a 6)X dst donor
    (Scopes.cut G Q O S H L K a hf hu W R source six operator operand dst room) chosen).
Qed.

Section Application.
Context {G e tags c d C s T x l a t}
 (view:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t).
Variables D E ac bc A B cp cq i j r S J Y N W R V H L K : term.
Let v:=ApplicationBridge.registers a t D E ac bc A B cp cq i j r.
Let Q:=e 0. Let O:=e 1.
Theorem at_formation M P X p ax hx h q ay U hy g k
 (entry:derives G(TraceEntry.entry e))(space:derives G(TraceEntry.comparison_room e))
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (hl:derives G(Le h(e 8)))(kl:derives G(Le k(e 8)))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (first:derives G(Faithful.formed Q O tags d C T ax p X hx j))
 (chosen:derives G(Faithful.formed Q O tags d C T ay q U hy g))
 (dst:derives G(raw W R))(small:derives G(TypingProgram.model S O(Succ Q)J))
 (six:derives G(TypingProgram.model V R(Succ W)H))(saved:derives G(CertificateLabels.model Y N))
 (labels:derives G(CertificateLabels.model L K))
 (qw:derives G(Le Q W))(sw:derives G(Le S W))(yw:derives G(Le Y W))
 (vfit:derives G(Le(PhysicalWrites.width W)V))(lfit:derives G(Le(PhysicalWrites.width W)L))
 (room:derives G(Le(ArithmeticTermTowerBounds.iterate 153 S)W))
 (operator:derives G(ApplicationWrite.fn Y N S J v(t 10)))
 (operand:derives G(ApplicationWrite.arg Y N S J v(t 12)))
 (numbers:derives G(ApplicationWrite.grades Q O v))
 (donor:derives G(raw M P))(full_cut:derives G(ApplicationWrite.cut M P v X)):
 derives G(CertificateLabels.paired L K V H(a 2)D E(ApplicationWrite.proof v)x l U g).
Proof.
 pose(source:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 pose(sub:=receive G Q O S J Y N v(t 10)(t 12)W R M P X source small operator operand dst room donor full_cut).
 pose(written:=ApplicationWrite.from_cut G Q O S J Y N W R V H L K v(t 10)(t 12)X source dst small six saved labels
   qw sw yw vfit lfit operator operand numbers sub).
 pose(parent:=ApplicationBridge.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (SelectedNode.full view)(SelectedNode.labels view)written).
 pose(dep:=two_equal _ _ _ _ _ _ _ _ (fst(CaseContext.fields view))(eq_reflexivity _ _)
   (CaseContext.number _ _ _ _ _(SelectedNode.premises view))).
 exact(Choice.retarget G e tags h k d C T ax ay p q X hx U hy j g(a 2)L K V H D E
   (ApplicationWrite.proof v)x l entry space tagger hl kl hp hq dep first chosen parent).
Qed.
End Application.
Print Assumptions receive.
Print Assumptions at_formation.
