(** The local observation is about the two supplied physical tag rows, even
    when the parent query names its judgments by independent EA terms. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticOffsetShiftProgram ArithmeticCallArguments ArithmeticTypedSourceApplicationRules ArithmeticAdditionCancellation.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets RuleStorage.
From ManuscriptShiftNodes Require Node Physical Endpoint Edges Guards Space.
From ManuscriptShiftSyntax Require Ports.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftHandler Require Children Context Paired.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Lemma subject G op a d C u T (h:derives G(Eq(RuleGraph.label(TaggedReplay.instruction op)a)(tj d C u T))):
 derives G(Eq(Ports.subject op a)u).
Proof. destruct op;exact(fst(snd(snd(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ h)))). Qed.
Theorem assemble G e op a b ps qs w l r (base:Context.facts G e op a b ps qs)
 (q:derives G(Context.inputs e op a b ps qs w))
 (src:Physical.children G(Storage.ceiling(e 1))(e 21)op ps l)
 (dst:Physical.children G(Storage.ceiling(e 5))(e 22)op qs r)
 (x:derives G(Eq(Node.full op a l)(w 10)))(y:derives G(Eq(Node.full op b r)(w 12))):
 derives G(Schema.output e w).
Proof.
 pose(rem:=and_right _ _ _ q);pose(tags:=and_right _ _ _ rem);pose(fresh:=and_right _ _ _ tags).
 pose(images:=and_right _ _ _ fresh);pose(paid:=and_right _ _ _ images).
 pose(fee:=and_left _ _ _ paid);pose(amt:=and_right _ _ _ paid);pose(tab:=Context.tables base).
 pose(bank:=Models.table G e(w 8)(w 9)tab(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)fee)amt).
 pose(a0:=subject G op a _ _ _ _ (and_left _ _ _ q));pose(a1:=subject G op b _ _ _ _ (and_left _ _ _ rem)).
 assert(im:derives G(Schema.edge e(w 8)(w 9)(Ports.subject op a)(Ports.subject op b))).
 { eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ a0)|
   exact(ArithmeticEquality.symmetry _ _ _ a1)|exact(and_left _ _ _ images)]. }
 pose(split:=Ports.from_parent G(e 23)(e 6)(Succ(e 5))(e 24)(w 8)(w 9)op a b(Models.graph _ _ tab)im).
 pose(calls:=Children.run _ _ _ _ _ _ _ _ _ _ _ (Context.includes base)(Context.children base)src dst split fee amt).
 pose(old:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ x)
 (transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 1(and_left _ _ _ tags))(Space.original _ (e 1)(e 5)))).
 pose(new:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ y)
 (transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 1(and_left _ _ _ fresh))(Space.target _ (e 1)(e 5)))).
 pose(num:=Guards.numbers _ _ _ _ _ _ _ (Context.source base)(Context.target base)(Context.includes base)(Context.guard base)).
 pose(ranks:=Context.kept base).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact x|exact y|].
 destruct op.
 - exact calls.
 - exact calls.
 - exact(Edges.full _ _ _ _ _ _ _ _ product_case a b l r bank old new num ranks calls).
 - exact(Edges.join _ _ _ _ _ _ _ _ ArithmeticBinaryConstructors.LamNode _ _ _ _ bank old new(fst calls)(snd calls)).
 - exact(Edges.join _ _ _ _ _ _ _ _ ArithmeticBinaryConstructors.AppNode _ _ _ _ bank old new(fst calls)(snd calls)).
 - exact calls.
Qed.
Theorem read G e op a b ps qs w (base:Context.facts G e op a b ps qs)(q:derives G(Context.inputs e op a b ps qs w)):
 derives G(Schema.output e w).
Proof.
 pose(ts:=and_right _ _ _(and_right _ _ _ q)).
 eapply(Paired.twice G _ _ _ _ op a b ps qs (w 10)(w 11)(w 12)(w 13)_ (Context.old_size base)(Context.new_size base)
 (Models.original _ _ (Context.tables base))(Models.fresh _ _ (Context.tables base))(and_left _ _ _ ts)(and_left _ _ _(and_right _ _ _ ts))).
 intros J f m l r first second eq1 eq2;unfold Schema.output,Schema.edge;rewrite ArithmeticOffsetShiftProgram.fact_rename.
 pose proof(m _ q)as query;rewrite Context.input_ren in query;rewrite TagPackets.ceiling_ren in first,second.
 exact(assemble J(act f e)op(act f a)(act f b)(map(rn f)ps)(map(rn f)qs)(act f w)l r
 (Context.move _ _ _ _ _ _ _ _ _ m base)query first second eq1 eq2).
Qed.
Print Assumptions read.
