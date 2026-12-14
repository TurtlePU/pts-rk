(** Final principal writes from the literal selected binder site. The bound
    on a body key is paid before constructing the enclosing CAbstraction. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBinder Require Write.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptSourceTyping Require FormationSites PhysicalWrites ProductLift.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceStageTyping Require ProductPair.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticCallArguments ArithmeticCheckerRules ArithmeticHornProofs ArithmeticCallSyntax ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.params {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.

Theorem product G e c v a b base x y
 (world:Schema.world G e)(req:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v SubjectTags.product_case a b)
 (domain:derives G(fact(v 18)(Succ(v 17)) Code[a 2;b 9;x]))
 (family:derives G(fact(v 18)(Succ(v 17)) Code[Succ(a 2);b 11;y]))
 (regs:Workspace.small G(FormationSites.product_regs a(v 7)(v 8)(b 9)(b 11)x y)base)
 (fee:le G(PhysicalWrites.width base)(v 22))
 (classifier:derives G(Eq(TypingProgram.sort(a 11))(v 9)))(grade:derives G(Eq Zero(v 10))):
 derives G(Request.result v).
Proof.
 pose (r:=FormationSites.product_regs a(v 7)(v 8)(b 9)(b 11)x y).
 pose (banks:=Write.banks req).
 pose (n:=Write.decoded world req site).
 pose (numbers:=ProductLift.numbers _ _ _ _ (SelectedNode.premises site)).
 pose (copy:=Write.original world req).
 pose (wf:=Write.context_row req).
 pose (context:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ n)
   (eq_reflexivity _ _)(eq_reflexivity _ _)wf).
 pose (posted:=PhysicalWrites.write G base(v 15)(v 16)(v 17)(v 18)(v 19)(v 20)SubjectTags.product_case r Zero Zero
  (and_left _ _ _(and_right _ _ _ banks))(and_right _ _ _(and_right _ _ _ banks))
  (transitive _ _ _ _ fee(Write.six_room req))(transitive _ _ _ _ fee(Write.labels_room req))
  regs(zero _ _)(zero _ _)
  (and_intro _ _ _ context(and_intro _ _ _ domain(and_intro _ _ _ family(eq_reflexivity _ _))))
  (and_intro _ _ _(copy _ _ (and_left _ _ _ numbers))
   (and_intro _ _ _(copy _ _ (and_left _ _ _(and_right _ _ _ numbers)))
   (and_intro _ _ _(copy _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ numbers))))
   (and_intro _ _ _(copy _ _ (and_right _ _ _(and_right _ _ _(and_right _ _ _ numbers))))(eq_reflexivity _ _)))))
  (eq_reflexivity _ _)).
 eapply Write.finish; [exact(transitive _ _ _ _(Write.key_price _ SubjectTags.product_case r base regs)fee)|
 exact n| |exact(SelectedNode.labels site)|exact classifier|exact grade|exact posted].
 eapply transitivity;[|exact(SelectedNode.full site)]. apply ProductPair.full;
 first[exact(symmetry _ _ _(SelectedNode.params site 4 ltac:(cbn;lia)))|
 exact(symmetry _ _ _(SelectedNode.params site 5 ltac:(cbn;lia)))|apply eq_reflexivity].
Qed.

Local Lemma lambda_numbers G W R a
 (original:derives G(FormationSites.premises W R ArithmeticCheckerRules.rule_lambda a)):
 derives G(And(fact R(Succ W) Natural[a 7;a 9])(fact R(Succ W) Natural[a 8;a 10])).
Proof.
 unfold FormationSites.premises in original.
 cbn [ArithmeticCheckerRules.rule_lambda ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in original.
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map] in original.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in original.
 let rec field h:=first[exact(and_left _ _ _ h)|let next:=constr:(and_right _ _ _ h)in field next] in
 apply and_intro;field original.
Qed.

Theorem abstraction G e c v a b B q g base
 (world:Schema.world G e)(req:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v SubjectTags.lambda_case a b)
 (body:derives G(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)(Succ(a 2))
  (TypingProgram.extend(v 7)(b 11))(TypingProgram.extend(v 8)(a 9))q(b 13)(b 14)B(a 10)))
 (maximum:derives G(fact(v 16)(Succ(v 15)) Maximum[Succ(a 9);a 10;g]))
 (regs:Workspace.small G(FormationSites.lambda_regs a(v 7)(v 8)(b 11)(b 13)B q g)base)
 (marks:le G(b 14)base)(fee:le G(PhysicalWrites.width base)(v 22))
 (classifier:derives G(Eq(TypingProgram.prod(a 7)(a 8)(b 11)B)(v 9)))
 (grade:derives G(Eq g(v 10))):derives G(Request.result v).
Proof.
 pose(r:=FormationSites.lambda_regs a(v 7)(v 8)(b 11)(b 13)B q g).
 pose(banks:=Write.banks req).
 pose(numbers:=lambda_numbers _ _ _ _ (SelectedNode.premises site)).
 pose(copy:=Write.original world req).
 pose(posted:=PhysicalWrites.write G base(v 15)(v 16)(v 17)(v 18)(v 19)(v 20)SubjectTags.lambda_case r(b 14)Zero
  (and_left _ _ _(and_right _ _ _ banks))(and_right _ _ _(and_right _ _ _ banks))
  (transitive _ _ _ _ fee(Write.six_room req))(transitive _ _ _ _ fee(Write.labels_room req))
  regs marks(zero _ _)
  (and_intro _ _ _(and_left _ _ _ body)(eq_reflexivity _ _))
  (and_intro _ _ _(copy _ _ (and_left _ _ _ numbers))
   (and_intro _ _ _(copy _ _ (and_right _ _ _ numbers))
   (and_intro _ _ _ maximum(eq_reflexivity _ _))))
  (and_intro _ _ _(and_right _ _ _ body)(eq_reflexivity _ _))).
 eapply Write.finish;[exact(transitive _ _ _ _(Write.key_price _ SubjectTags.lambda_case r base regs)fee)|
 exact(Write.decoded world req site)|exact(SelectedNode.full site)| |exact classifier|exact grade|exact posted].
 eapply transitivity;[|exact(SelectedNode.labels site)].
 apply ArithmeticBinaryConstructors.binary_equal;[|apply eq_reflexivity].
 apply ArithmeticBinaryConstructors.binary_equal;apply ArithmeticCallCongruence.pair_equal;
 first[apply eq_reflexivity|exact(symmetry _ _ _(SelectedNode.params site 5 ltac:(cbn;lia)))|
 exact(symmetry _ _ _(SelectedNode.params site 6 ltac:(cbn;lia)))].
Qed.
Print Assumptions product.
Print Assumptions abstraction.
