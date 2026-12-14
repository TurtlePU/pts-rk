(** One Code row on the exact fully tagged product determines the two
    erasures used by ax_pi. The original rule's own maximum and numeral
    determine its displayed classifier. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require Import FormationSites PhysicalWrites.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction TypingViews.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From AgreementIntegration Require AgreementProductView AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticCheckerRules ArithmeticArgumentPruning
 ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticHornProofs ArithmeticTermTowerBounds
 ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R q xs:=(fact R(Succ W)q xs).
Lemma numbers G W R z (F:derives G(FormationSites.premises W R rule_product z)):
 derives G(And(row W R Natural[z 6;z 8])(And(row W R Natural[z 7;z 9])
  (And(row W R Maximum[Succ(z 8);z 9;z 10])(row W R Natural[z 11;z 10])))).
Proof.
 unfold FormationSites.premises in F;cbn [rule_product ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in F;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map] in F.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in F.
 let rec pick h:=first[exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r] in
 repeat first[pick F|apply and_intro].
Qed.
Lemma labels_move L K f:rename_formula f(CertificateLabels.model L K)=CertificateLabels.model(rn f L)(rn f K).
Proof. unfold CertificateLabels.model;rewrite ArithmeticPositiveClosureSyntax.least_rename,
 ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition output z D E A B V H L K:=
 CertificateLabels.paired L K V H(z 2)D E (node CProduct[z 6;z 7;A;B])(prod(z 6)(z 7)A B)
 SubjectTags.zero_sort(sort(z 11))Zero.
Lemma output_move z D E A B V H L K f:rename_formula f(output z D E A B V H L K)=
 output(act f z)(rn f D)(rn f E)(rn f A)(rn f B)(rn f V)(rn f H)(rn f L)(rn f K).
Proof. unfold output,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed;cbn[rename_formula];rewrite !fact_rename;
 cbn [map];rewrite LabelViews.code_ren,AgreementProductView.product_ren;unfold SubjectTags.zero_sort,sort;
 rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Ltac move_fact m h q:=pose proof(m _ h)as q;rewrite fact_rename in q.
Theorem from_code G z pd pf A ha B hb base Q tags W R S J V H L K D E all
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (source_bound:derives G(Le(SubjectTags.node SubjectTags.product_case(product_source z pd pf A ha B hb))Q))
 (sources:RuleStorage.previous G Q tags SubjectTags.product_case(product_source z pd pf A ha B hb))
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model S R(Succ W)J))
 (new:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model L K))
 (wroom:derives G(Le W base))(sroom:derives G(Le S base))
 (vfit:derives G(Le(PhysicalWrites.width base)V))(lfit:derives G(Le(PhysicalWrites.width base)L))
 (facts:derives G(FormationSites.premises W R rule_product z))
 (ctx:derives G(row S J Children[z 2;D;E]))
 (whole:derives G(row S J Code[z 2;SubjectTags.data SubjectTags.product_case(product_source z pd pf A ha B hb);all])):
 derives G(linked Q tags SubjectTags.product_case(product_source z pd pf A ha B hb)V H L K(z 2)D E
 (node CProduct[z 6;z 7;A;B])(sort(z 11))Zero).
Proof.
 apply and_intro;[exact(PhysicalWrites.source _ _ _ _ _ tagger source_bound sources)|].
 change(derives G(output z D E A B V H L K)).
 eapply(AgreementProductView.open_product G S R(Succ W)J(z 2)(z 6)(z 7)A B all);[exact old|exact whole|].
 intros I f p m selection;rewrite output_move.
 pose proof(numbers _ _ _ _ facts)as ns. pose(a:=and_left _ _ _ ns). pose(b:=and_left _ _ _(and_right _ _ _ ns)).
 pose(mx:=and_left _ _ _(and_right _ _ _(and_right _ _ _ ns))). pose(high:=and_right _ _ _(and_right _ _ _(and_right _ _ _ ns))).
 move_fact m a a1. move_fact m b b1. move_fact m mx m1. move_fact m high h1. move_fact m ctx cx.
 pose proof(m _ old)as sm;pose proof(m _ new)as sn;rewrite TypingViews.model_ren in sm,sn.
 pose proof(m _ raw)as r;rewrite model_rename in r.
 pose proof(m _ labels)as l;rewrite labels_move in l.
 pose proof(m _ vfit)as v1;pose proof(m _ lfit)as l1.
 change(derives I(Le(rn f(ArithmeticTermTowerBounds.iterate 256 base))(rn f V)))in v1.
 change(derives I(Le(rn f(ArithmeticTermTowerBounds.iterate 256 base))(rn f L)))in l1.
 rewrite ArithmeticTermTowerBounds.iterate_rename in v1,l1.
 destruct selection as [dom cod _ _ _ _ _ _ _ _ _].
 pose(S0:=m _ sroom). pose(W0:=m _ wroom).
 pose(incl:=transitive _ _ _ _ S0(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _)v1)).
 pose(copy:=fun op xs=>AgreementRebase.store I (rn f W)(rn f R)(rn f S)(rn f J)(rn f W)(rn f R)(rn f V)(rn f H) op xs
  r r(reflexive _ _)sm sn incl).
 pose(reg:=product_regs(act f z)(rn f D)(rn f E)(rn f A)(rn f B)(p 9)(p 10)).
 assert(bounds:Workspace.small I reg(rn f base)).
 { intros [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]];
  first[exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 cx)S0)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 cx)S0)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 cx)S0)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 a1)W0)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 b1)W0)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 dom)S0)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 cod)S0)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 a1)W0)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 b1)W0)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 h1)W0)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 h1)W0)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 dom)S0)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 cod)S0)|destruct i;apply zero]. }
 apply(PhysicalWrites.write I (rn f base)(rn f W)(rn f R)(rn f V)(rn f H)(rn f L)(rn f K)
 SubjectTags.product_case reg Zero Zero sn l v1 l1 bounds(zero _ _)(zero _ _)).
 - repeat first[exact(copy _ _ cx)|exact(copy _ _ dom)|exact(copy _ _ cod)|apply eq_reflexivity|apply and_intro].
 - repeat first[exact a1|exact b1|exact m1|exact h1|apply eq_reflexivity|apply and_intro].
 - apply eq_reflexivity.
Qed.
Print Assumptions from_code.
