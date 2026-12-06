(** Install at the caller's literal receiver and charge the certificate to
    its own stage, independently of the size of either receiving table. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Formation.
From ManuscriptSourceTyping Require PhysicalWrites FormationSites.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Writes Pricing.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticModelCarrier
 ArithmeticCallArguments ArithmeticNaturalFunctionality ArithmeticFactTransport ArithmeticTypedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.

Lemma key_price G k r base (fit:Workspace.small G r base) :
 le G (Pricing.written k r) (PhysicalWrites.width base).
Proof.
 pose proof (Workspace.pay G (Pricing.written k Var) r base
   ltac:(destruct k;vm_compute;lia) fit) as bound.
 destruct k;unfold Pricing.written,TypingProgram.node in bound;
 rewrite ArithmeticTypedVariable.unary_subst,TypingRows.codes_sub in bound;exact bound.
Qed.

Section Node.
Context {G e c v k a b} (world:Schema.world G e)
 (req:derives G(Request.inputs(t e)(e 1)c v))(site:Walk.site G e c v k a b).
Let entry:=Agreement.entry _ _ _ world.
Let old:=and_left _ _ _(and_left _ _ _ entry).
Let rest:=and_right _ _ _(and_right _ _ _ req).
Let prefix:=and_left _ _ _ rest.
Definition banks:=and_left _ _ _(and_right _ _ _ rest).
Definition funds:=and_right _ _ _(and_right _ _ _ rest).
Let widths:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ funds))).
Definition six_room:=and_left _ _ _(and_right _ _ _(and_right _ _ _ widths)).
Definition labels_room:=and_right _ _ _(and_right _ _ _(and_right _ _ _ widths)).
Definition context_row:=and_left _ _ _(and_right _ _ _ prefix).
Definition original op xs (h:derives G(fact(t e 21)(Succ(t e 20))op xs)) :
 derives G(fact(v 16)(Succ(v 15))op xs):=
 ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _
 (transitive _ _ _ _(Formation.original_width _ _ _ (and_left _ _ _ entry)
   (and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))) (and_left _ _ _ widths))
 old(and_left _ _ _ banks)h.
Lemma decoded : derives G(Eq(a 2)(v 6)).
Proof.
 pose proof(SelectedNode.original_judgment site)as label;rewrite SelectedNode.judgment in label.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ label)as [d _].
 pose(num:=CaseContext.number _ _ _ _ _(SelectedNode.premises site)).
 exact(ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ old
   (two_equal _ _ _ _ _ _ _ _ d(eq_reflexivity _ _)num)(and_left _ _ _ prefix)).
Qed.
End Node.

Theorem finish G v n s marks T g q
 (cost:le G q(v 22))(depth:derives G(Eq n(v 6)))(full:derives G(Eq s(v 4)))
 (labels:derives G(Eq marks(v 5)))(classifier:derives G(Eq T(v 9)))(grade:derives G(Eq g(v 10)))
 (pair:derives G(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)n(v 7)(v 8)q s marks T g)):
 derives G(Request.result v).
Proof.
 apply(Request.put G v q cost);apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ Rule [n;v 7;v 8;q;s;T;g] _);
   [repeat split;first[assumption|apply eq_reflexivity|exact tt]|exact(and_left _ _ _ pair)].
 - exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)labels(and_right _ _ _ pair)).
Qed.
Print Assumptions key_price.
Print Assumptions decoded.
Print Assumptions finish.
