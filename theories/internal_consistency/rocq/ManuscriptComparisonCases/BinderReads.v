(** Domain and body comparison on two literal products or two abstractions.
    The original successor-depth numeral in each clause identifies the
    written depth codes. Equal domain terms identify the extended context. *)
From Stdlib Require Import List Lia.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode ClauseView TaggedNode.
From ManuscriptGeneratedComparison Require ApplicationStep PhysicalRead.
From ManuscriptSourceStageTyping Require ComparisonRows.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptSourceTyping Require FormationSites.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticNaturalInjectivity
 ArithmeticHornInstanceSyntax ArithmeticHornProofs ArithmeticClauseInvariant ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation sort:= (unary TSort).
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.height {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.depth {G e tags p d C s T x l k a b}.
Definition kind (lam:bool):=if lam then SubjectTags.lambda_case else SubjectTags.product_case.
Definition second (lam:bool):=if lam then 2 else 1.
Definition depth (body:bool)(a:nat->term):=if body then a 3 else a 0.
Definition ctx (body:bool)(a:nat->term):=if body then binary GExtend(a 1)(a 4) else a 1.
Definition subject (lam body:bool)(a:nat->term):=if body then a(if lam then 6 else 5) else a 4.
Definition ty (lam body:bool)(a:nat->term):=if body then (if lam then a 5 else sort(a 7)) else sort(a(if lam then 7 else 6)).
Definition slot (lam body:bool):=if body then second lam else 0.
Definition proof (lam body:bool)(t:nat->term):=SelectedNode.subtree(kind lam)t(slot lam body).
Definition full (lam body:bool)(t:nat->term):=t(if lam then (if body then 13 else 11) else (if body then 11 else 9)).
Definition label (lam body:bool)(t:nat->term):=t(if lam then (if body then 14 else 12) else (if body then 12 else 10)).
Definition value (body:bool) n:=if body then Succ n else n.
Lemma number G W R lam body a (guards:derives G(FormationSites.premises W R(ClauseView.clause(kind lam))a)):
 derives G(fact R(Succ W)Natural[depth body a;value body(a 2)]).
Proof.
 destruct body;[|apply(CaseContext.number _ _ _ _ _ guards)].
 destruct lam;unfold FormationSites.premises in guards;
 cbv beta iota zeta delta [kind ClauseView.clause ArithmeticCheckerRules.rule_product ArithmeticCheckerRules.rule_lambda
 ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas] in guards;
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in guards.
 all:let rec field h:=first[exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in field r]in field guards.
Qed.
Section Child.
Variables (G:list formula)(e:nat->term)(tags p d C s T x l h:term)(lam body:bool)(a t:nat->term).
Variable v:CaseContext.site G e tags p d C s T x l(kind lam)a t.
Lemma original : derives G(fact(e 1)(Succ(e 0))Tree[proof lam body t;tj(depth body a)(ctx body a)(subject lam body a)(ty lam body a)]).
Proof. destruct lam,body;exact(SelectedNode.children v _ ltac:(cbn;lia)) || 
 first[exact(SelectedNode.children v 2 ltac:(cbn;lia))|exact(SelectedNode.children v 1 ltac:(cbn;lia))|exact(SelectedNode.children v 0 ltac:(cbn;lia))]. Qed.
Lemma tagged : derives G(SubjectTags.row(Storage.ceiling(e 0))tags(proof lam body t)(full lam body t)(label lam body t)).
Proof. destruct lam,body;first[exact(SelectedNode.tag_rows v 0 _ eq_refl)|exact(SelectedNode.tag_rows v 1 _ eq_refl)]. Qed.
Lemma credit (md:derives G(Depth.model(e 18)(e 19)))(tree:derives G(Depth.tree(e 18)(e 19)p h)):
 derives G(PhysicalRead.credit true(e 18)(e 19)(proof lam body t)h).
Proof.
 pose(P:=CaseContext.height v h tree).
 eapply(PhysicalRead.physical_child G _ _ _ _ (TaggedNode.proofs(kind lam)t)(slot lam body) _ _);[destruct lam,body;reflexivity|exact md|exact P].
Qed.
End Child.
Theorem compare G e tags h k z parent p q d C s T U x l y b lam body a t a' t'
 (window:CaseContext.window G e tags h k z parent)
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (L:CaseContext.site G e tags p d C s T x l(kind lam)a t)(R:CaseContext.site G e tags q d C s U y b(kind lam)a' t'):
 CaseContext.output G e z(value body(a 2))(ty lam body a)(ty lam body a')(full lam body t)(full lam body t').
Proof.
 destruct window as [F _ _ inside at_start _ ih].
 pose(old:=Resources.original _ _ F).
 destruct(CaseContext.fields L)as [ld [lc [ls lt]]]. destruct(CaseContext.fields R)as [rd [rc [rs rt]]].
 pose(outer:=ArithmeticEquality.transitivity _ _ _ _ ls(symmetry _ _ _ rs)).
 assert(dom:derives G(Eq(a 4)(a' 4)))by(destruct lam;eapply ArithmeticBinaryConstructors.binary_first;exact outer).
 assert(binder:derives G(Eq(ctx body a')(ctx body a))).
 { pose(common:=ArithmeticEquality.transitivity _ _ _ _ rc(symmetry _ _ _ lc)).
   destruct body;[exact(ArithmeticBinaryConstructors.binary_equal _ _ _ _ _ _ common(symmetry _ _ _ dom))|exact common]. }
 assert(term_eq:derives G(Eq(subject lam body a')(subject lam body a))).
 { apply symmetry;destruct body;[destruct lam;eapply ArithmeticBinaryConstructors.binary_second;exact outer|exact dom]. }
 pose(n:=number G _ _ lam body a(SelectedNode.premises L)).
 pose(n':=number G _ _ lam body a'(SelectedNode.premises R)).
 pose(n0:=CaseContext.number G _ _ _ _ (SelectedNode.premises L)).
 pose(same_n:=CaseContext.depth R (a 2)old(two_equal _ _ _ _ _ _ _ _ ld(eq_reflexivity _ _)n0)).
 assert(common:derives G(Eq(value body(a' 2))(value body(a 2))))by(destruct body;[apply successor|];exact same_n).
 pose(depth_eq:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ old
   (two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)common n')n).
 pose(A:=original _ _ _ _ _ _ _ _ _ _ lam body _ _ L).
 pose(B:=original _ _ _ _ _ _ _ _ _ _ lam body _ _ R).
 pose(B':=ApplicationStep.aligned _ _ _ _ _ _ _ _ _ _ _ B depth_eq binder term_eq).
 pose(reg:=ComparisonRows.registers(proof lam body t)(proof lam body t')(depth body a)(ctx body a)(subject lam body a)(ty lam body a)(ty lam body a')
   (value body(a 2))(full lam body t)(label lam body t)(full lam body t')(label lam body t')z).
 eapply(PhysicalRead.at_slot G _ reg _ _ _ h k z true true eq_refl(Resources.tower _ _ F)inside at_start ih).
 - exact(and_intro _ _ _ A(and_intro _ _ _ B'(and_intro _ _ _ n(and_intro _ _ _
   (tagged _ _ _ _ _ _ _ _ _ _ lam body _ _ L)(tagged _ _ _ _ _ _ _ _ _ _ lam body _ _ R))))).
 - exact(credit _ _ _ _ _ _ _ _ _ _ h lam body _ _ L(Resources.depth _ _ F)hp).
 - exact(credit _ _ _ _ _ _ _ _ _ _ k lam body _ _ R(Resources.depth _ _ F)hq).
Qed.
Print Assumptions compare.
