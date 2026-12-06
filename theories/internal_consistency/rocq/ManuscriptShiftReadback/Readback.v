(** Open the selected original proof and compute its actual tagger outputs.
    The same key certifies the weakened judgment, height and full offset. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTypedSourceTreeViews
 ArithmeticDomainSyntax ArithmeticModelCarrier ArithmeticEquality.
From ManuscriptFormationGraph Require CutState.
From ManuscriptShiftInduction Require Selected.
From ManuscriptShiftSchema Require Schema Models Query.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation row W R := (fact R(Succ W)).
Definition use G e j cap k a t Z:=forall J f,mv G J f->forall p h u l,
 derives J(CutState.stored(act f e)(rn f j)p h)->le J h(rn f cap)->
 derives J(TagPackets.ready_formula(rn f(e 5))(rn f(e 22))p u l)->
 derives J(Schema.edge(act f e)(rn f k)(rn f a)(rn f t)u)->derives J(rename_formula f Z).

Lemma next G J f e j cap k a t Z (m:mv G J f)(go:use G e j cap k a t Z):
 use J(act f e)(rn f j)(rn f cap)(rn f k)(rn f a)(rn f t)(rename_formula f Z).
Proof.
 intros I g mg p h u l stored paid ready edge.
 assert(comp:mv G I(fun i=>g(f i)))by(intros A H;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply mg,m,H).
 rewrite ArithmeticDomainSyntax.rename_formula_comp. apply(go I _ comp p h u l).
 - unfold CutState.stored,act in stored|-*; cbv beta in stored|-*; rewrite !ArithmeticEquality.rename_term_comp in stored;exact stored.
 - rewrite <-ArithmeticEquality.rename_term_comp;exact paid.
 - unfold act in ready|-*;rewrite !ArithmeticEquality.rename_term_comp in ready;exact ready.
 - unfold Schema.edge,act in edge|-*;cbv beta in edge|-*;rewrite !ArithmeticEquality.rename_term_comp in edge;exact edge.
Qed.

Local Ltac carry tr m t:=pose proof(m _ tr)as t;rewrite fact_rename in t;cbn [map]in t;
 rewrite ?ArithmeticTypedSourceTreeViews.tj_rename in t.
Lemma chosen G e c d C s T dn D u A cap k a t l p h Z
 (inc:le G(e 1)(e 5))(src:derives G(model(e 5)(e 6)(Succ(e 5))))
 (model:derives G(SubjectTags.model(Storage.ceiling(e 5))(e 22)))
 (old:derives G(row(e 1)(e 2)Tree[c;tj d C s T]))
 (tag:derives G(Schema.tag e true c t l))(image:derives G(Schema.edge e k a s u))
 (kc:le G(Add k c)(e 5))(amount:le G a(e 5))
 (stored:derives G(CutState.stored e(tj dn D u A)p h))(paid:le G h cap)
 (link:derives G(Selected.link Schema.K e c(tj d C s T)p(tj dn D u A)))
 (go:use G e(tj dn D u A)cap k a t Z):derives G Z.
Proof.
 pose(tr:=and_left _ _ _(and_right _ _ _ stored)).
 pose(packet:=TagInduction.typing _ _ _ _ _ _ _ _ _ src model tr).
 eapply(TagPackets.open_packet _ _ _ _ _ packet). intros J f m x marks ready.
 pose proof(m _ stored)as out;rewrite CutState.stored_ren in out.
 eapply(go J f m (rn f p)(rn f h)x marks out(m _ paid)).
 - destruct ready as [r full labels]. exact(and_intro _ _ _ r(and_intro _ _ _ full labels)).
 - pose proof(m _ link)as ln;rewrite Selected.link_ren,!ArithmeticTypedSourceTreeViews.tj_rename in ln.
   carry old m old0. carry tr m new0.
   pose proof(m _ tag)as left;unfold Schema.tag,SubjectTags.row in left;rewrite fact_rename in left;
   cbn[map rename_term]in left;rewrite TagPackets.ceiling_ren in left.
   pose proof(m _ image)as im;unfold Schema.edge in im;rewrite ArithmeticOffsetShiftProgram.fact_rename in im.
   destruct ready as [r full labels].
   eapply(Query.at_child J(act f e) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
   + eapply imp_elim;[exact ln|apply TagPackets.typed_tj].
   + exact(m _ inc).
   + exact old0.
   + exact new0.
   + exact left.
   + exact r.
   + exact im.
   + exact(m _ kc).
   + exact(m _ amount).
Qed.

Theorem read G e c d C s T dn D u A cap k a t l Z
 (inc:le G(e 1)(e 5))(src:derives G(model(e 5)(e 6)(Succ(e 5))))
 (model:derives G(SubjectTags.model(Storage.ceiling(e 5))(e 22)))
 (old:derives G(row(e 1)(e 2)Tree[c;tj d C s T]))
 (tag:derives G(Schema.tag e true c t l))(image:derives G(Schema.edge e k a s u))
 (kc:le G(Add k c)(e 5))(amount:le G a(e 5))
 (answer:derives G(Selected.answer Schema.K e c(tj d C s T)(tj dn D u A)cap))
 (go:use G e(tj dn D u A)cap k a t Z):derives G Z.
Proof.
 eapply(Selected.read _ _ _ _ _ _ _ _ answer);intros J f p h m stored paid link.
 carry old m old0. pose proof(m _ tag)as left;unfold Schema.tag,SubjectTags.row in left;
 rewrite fact_rename in left;cbn[map rename_term]in left;rewrite TagPackets.ceiling_ren in left.
 pose proof(m _ image)as im;unfold Schema.edge in im;rewrite ArithmeticOffsetShiftProgram.fact_rename in im.
 pose proof(m _ src)as raw;rewrite model_rename in raw.
 pose proof(m _ model)as tagger;rewrite TagInductionRules.model_ren in tagger.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename in stored,link.
 pose(cont:=next _ _ _ _ _ _ _ _ _ _ m go).
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in cont.
 exact(chosen J(act f e) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (m _ inc)raw tagger old0 left im
 (m _ kc)(m _ amount)stored paid link cont).
Qed.
Print Assumptions read.
