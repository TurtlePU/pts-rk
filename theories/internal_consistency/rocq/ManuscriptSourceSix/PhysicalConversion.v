(** The six-rule proof and the source pass use the identical subject and labels.
    The classifier also records the original formation that supplied its grade. *)
From ManuscriptArithmeticElaboration Require Export SourceCapRoot ConversionInput.
From ManuscriptSourceSix Require Export SignedRows.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require Import SubjectTags TagInductionRules Storage TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBoundedBlockMapping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Definition formed Q R H d ctx A gradecode cf full labels g:=
 And(fact R(Succ Q)Tree[cf;tj d ctx A(unary TSort gradecode)])
 (And(fact R(Succ Q)Natural[gradecode;g])(TagPackets.ready_formula Q H cf full labels)).
Definition point e n c x h V T L K D E p A g:=
 And(SourceCapPacket.joined e n c x h)(CertificateLabels.paired L K V T n D E p x h A g).
Definition at_classifier e n c x h V T L K D E p A g Q R H d ctx raw_type gradecode cf labels:=
 And(formed Q R H d ctx raw_type gradecode cf A labels g)(point e n c x h V T L K D E p A g).
Lemma small_point e n c x h V T L K D E p A g:bounded(point e n c x h V T L K D E p A g).
Proof. unfold point;apply bounded_and.
 - unfold SourceCapPacket.joined;apply bounded_and;[|apply fact_bounded]. unfold PassScopePacket.fields;apply bounded_and.
   + unfold TagPackets.ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor].
   + unfold PassScopes.pair;apply bounded_and;apply fact_bounded.
 - unfold CertificateLabels.paired;apply bounded_and;apply fact_bounded.
Qed.
Lemma small e n c x h V T L K D E p A g Q R H d ctx raw_type gradecode cf labels:
 bounded(at_classifier e n c x h V T L K D E p A g Q R H d ctx raw_type gradecode cf labels).
Proof. apply bounded_and;[|apply small_point]. unfold formed;apply bounded_and;[apply fact_bounded|].
 apply bounded_and;[apply fact_bounded|unfold TagPackets.ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor]]. Qed.
Definition classifier_size n D E p x A B g q:=NumericFormation.width TypingProgram.conversion
 (codes[n;D;E;A;B;p;q;x;g]).
Definition labels_size A B p q h:=SignedRows.price[A;B;p;q;h].
Lemma label_address A B p q h:subst_term(SignedRows.regs[A;B;p;q;h])
 (invoke Tree[CertificateLabels.certificate conversion_case Var;CertificateLabels.marks conversion_case Var])=
 invoke Tree[ConversionInput.code A B p q;h].
Proof. reflexivity. Qed.
Lemma convert_labels G L K A B p q h (md:derives G(CertificateLabels.model L K))
 (old:derives G(CertificateLabels.row L K p h))(space:derives G(Le(labels_size A B p q h)L)):
 derives G(CertificateLabels.row L K(ConversionInput.code A B p q)h).
Proof.
 pose(a:=SignedRows.regs[A;B;p;q;h]).
 apply(CertificateLabels.install G L K conversion_case a md).
 - intros i _;eapply transitive;[apply RuleStorage.component|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact space].
 - apply and_intro;[exact old|apply eq_reflexivity].
 - eapply transitive;[|exact space]. change(derives G(Le(invoke Tree[ConversionInput.code A B p q;h])(labels_size A B p q h))). rewrite <-(label_address A B p q h).
   apply Workspace.pay;[vm_compute;lia|apply SignedRows.fits].
Qed.
Lemma from_signed G V R m T L K n D E p x h A B g q l r
 (md:derives G(TypingProgram.model V R m T))(labels:derives G(CertificateLabels.model L K))
 (child:derives G(CertificateLabels.paired L K V T n D E p x h A g))
 (left:derives G(SignedRows.er V T n A l))(right:derives G(SignedRows.er V T n B r))
 (eqn:derives G(SignedRows.row V T n q l r))
 (width:derives G(Le(classifier_size n D E p x A B g q)V))
 (price:derives G(Le(labels_size A B p q h)L)):
 derives G(CertificateLabels.paired L K V T n D E(ConversionInput.code A B p q)x h B g).
Proof.
 apply and_intro;[|exact(convert_labels _ _ _ _ _ _ _ _ labels (and_right _ _ _ child) price)].
 eapply (ConversionInput.from_entries G V R m T n D E p x A B g q l r);[exact md| |].
 - apply and_intro;[exact(and_left _ _ _ child)|apply and_intro;[exact left|apply and_intro;[exact right|exact eqn]]].
 - exact(NumericFormation.price _ TypingProgram.conversion (SignedRows.regs[n;D;E;A;B;p;q;x;g]) _ _
     (SignedRows.fits G _) width).
Qed.
Lemma parent_tag G e n a (root:derives G(Le(SubjectTags.node conversion_case a)(e 7)))
 (tables:derives G(SourceCapPacket.resources e))(depth:derives G(Le n(ceiling(e 0))))
 (child:derives G(SourceCapPacket.joined e n(a 7)(a 9)(a 10))):
 derives G(SourceCapPacket.joined e n(SubjectTags.node conversion_case a)(a 9)(a 10)).
Proof.
 pose(F:=and_left _ _ _ child).
 eapply(SourceCapRows.from_children _ _ _ _ _ _ _ _ n conversion_case a Zero Zero).
 - exact(and_left _ _ _ tables).
 - exact(and_left _ _ _ (and_right _ _ _ tables)).
 - exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tables))).
 - exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tables)))).
 - exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tables)))).
 - exact root.
 - exact depth.
 - exact(LeafOccurrence.evidence_of _ _ _ _ _ _ (and_left _ _ _ F)).
 - exact tt.
 - exact(and_right _ _ _ F).
 - exact(and_right _ _ _ child).
Qed.
Theorem graft G e n a V R m T L K D E p A B g q left right Q F H d ctx raw_type gradecode cf labels
 (tables:derives G(SourceCapPacket.resources e))(root:derives G(Le(SubjectTags.node conversion_case a)(e 7)))
 (depth:derives G(Le n(ceiling(e 0))))(md:derives G(TypingProgram.model V R m T))
 (tagged:derives G(CertificateLabels.model L K))
 (child:derives G(point e n(a 7)(a 9)(a 10)V T L K D E p A g))
 (target:derives G(formed Q F H d ctx raw_type gradecode cf B labels g))
 (l:derives G(SignedRows.er V T n A left))(r:derives G(SignedRows.er V T n B right))
 (proof:derives G(SignedRows.row V T n q left right))
 (width:derives G(Le(classifier_size n D E p(a 9) A B g q)V))
 (price:derives G(Le(labels_size A B p q(a 10))L)):
 derives G(at_classifier e n(SubjectTags.node conversion_case a)(a 9)(a 10)V T L K D E
 (ConversionInput.code A B p q)B g Q F H d ctx raw_type gradecode cf labels).
Proof.
 apply and_intro;[exact target|apply and_intro].
 - exact(parent_tag _ _ _ _ root tables depth (and_left _ _ _ child)).
 - eapply from_signed;[exact md|exact tagged|exact(and_right _ _ _ child)|exact l|exact r|exact proof|exact width|exact price].
Qed.
Print Assumptions small.
Print Assumptions from_signed.
Print Assumptions graft.
