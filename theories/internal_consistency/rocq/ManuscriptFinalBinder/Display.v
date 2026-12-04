(** Compare the received universe formation against the original product's
    displayed sort, using the strict occurrence of its domain proof. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBinder Require Physical Fees Product.
From ManuscriptFinalSort Require ChildUniverse.
From ManuscriptWholePair Require Schema Request Walk Children.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptSourceTyping Require ProductLift.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderUse Require Source.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation U:=(unary TSort).
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Theorem product G e c v a b(world:Schema.world G e)(req:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v SubjectTags.product_case a b):derives G(Product.canonical a v).
Proof.
 pose(node:=ManuscriptFinalBinder.Physical.from_site _ _ _ _ true a b world req site).
 pose(guards:=ManuscriptLookupPhysical.Physical.from_guards _ _ _ _
   (Binders.guard _ _ _ _ _ (Source.guard node))).
 pose(nums:=ProductLift.numbers _ _ _ _ (SelectedNode.premises site)).
 pose(src:=and_left _ _ _ req).
 pose(child:=Children.at_slot G(t e 20)(t e 8)c SubjectTags.product_case b 0 ltac:(cbn;lia)(SelectedNode.root site)
   (and_left _ _ _(and_right _ _ _ src),Workspace.field _ _ _ _ _ 0(and_left _ _ _ src))).
 pose proof(SelectedNode.original_judgment site)as eq;rewrite SelectedNode.judgment in eq.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eq)as [d [C [_ T]]].
 pose(cf:=and_left _ _ _(and_right _ _ _ req)). pose(form:=and_left _ _ _ cf).
 assert(align:derives G(Eq(tj(v 0)(v 1)(v 3)(U(v 11)))(tj(a 0)(a 1)(U(a 11))(U(v 11))))).
 { apply ArithmeticTypedSourceApplicationRules.tj_equal;[exact(symmetry _ _ _ d)|exact(symmetry _ _ _ C)|exact(symmetry _ _ _ T)|apply eq_reflexivity]. }
 pose(sel:=FormationChoice.Select G(t e)(e 1)(a 0)(a 1)(U(a 11))(v 9)(v 10)(v 12)(v 11)(v 13)(v 14)
  (and_intro _ _ _ (two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)align(and_left _ _ _ form))(and_right _ _ _ form))
  (and_left _ _ _(and_right _ _ _ cf))(and_right _ _ _(and_right _ _ _ cf))).
 exact(ChildUniverse.from_typing G(t e)(e 1)(a 0)(a 1)(a 4)(U(a 6))(b 7)(a 2)(a 11)(a 10)(v 9)(v 10)
  world(fst guards)(fst(snd guards))(and_right _ _ _(and_right _ _ _(and_right _ _ _ nums)))
  (Source.domain node)(transitive _ _ _ _ (and_right _ _ _ child)(Fees.horizon world req))sel).
Qed.
Print Assumptions product.
