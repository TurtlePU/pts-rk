From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From TableHierarchy Require Check Language.
From ModelQuery Require Import World Syntax.
From ModelData Require QueryColumn.
From ModelTruth Require Bridge.
From HSepAdapter Require Parameters Positive Trace Named Graph Spine Body.
Import ListNotations FirstOrder FunctionalSyntax.
Module T := TableHierarchy.Check.
Local Abbreviation r := Named.reg.
Local Abbreviation mv f a := (trename(ren f)a).
Lemma all_at w s i q (frame:Named.fields w s)
 (use:forall j(f:move w j)x,proves j(cap j 0 x)->
   proves j(Named.atom (Named.setname(Named.moved f s)i x)q)):
 proves w(Named.atom s(T.every i q)).
Proof.
 unfold Named.atom;rewrite Bridge.every_at,(proj1 frame).
 apply universal_intro,implication_intro.
 exact(use _ (enter w(cap(up w)0(variable fzero)))(variable fzero)(here_rule _ _)).
Qed.

Theorem from_value w s m i p f env a (fresh:forall j,env j<f)
 (frame:Named.fields w s)(laws:Graph.valid w)(fit:proves w(cap w 0 (s(r(env i)))))
 (chain:Trace.path w m (s(r(env i)))a)
 (answer:proves w(QueryColumn.answer(bank w)(Parameters.query p f env)(Parameters.params s p f env)a)):
 proves w(Named.atom s (TableHierarchy.Language.interpret(Theories.separation_formula(Spine.term m i)p) f env)).
Proof.
 apply Positive.from_column. set(q:=Parameters.query p f env). set(xs:=Parameters.params s p f env).
 apply(QueryColumn.open_answer w q xs a _ answer). intros j g y small column.
 change(proves j(frename(ren g)(Named.atom s(Positive.subset(Spine.term m i)p f env)))).
 rewrite Named.atom_move.
 apply(Named.put j (Named.moved g s) f _ y (Named.fields_move g s frame) small).
 set(v:=Named.setname(Named.moved g s)f y).
 pose proof(Named.fields_set j _ f y (Named.fields_move g s frame))as bank1.
 apply(all_at j v (S f) _ bank1). intros k h x xx.
 set(u:=Named.setname(Named.moved h v)(S f)x).
 pose proof(Named.fields_set k _ (S f) x (Named.fields_move h v bank1))as bank2.
 assert(prior:forall z,z<f->u(r z)=mv h(mv g(s(r z)))).
 { intros z lt;unfold u;rewrite Named.at_other by lia.
   unfold Named.moved,v;rewrite Named.at_other by lia;reflexivity. }
 assert(iy:u(r f)=mv h y).
 { unfold u;rewrite Named.at_other by lia;unfold Named.moved,v;now rewrite Named.at_hit. }
 assert(ix:u(r(S f))=x) by apply Named.at_hit.
 assert(tail:Parameters.params u p f env=map(trename(ren h))(map(trename(ren g))xs)).
 { unfold xs,Parameters.params;rewrite !map_map;apply map_ext_in;intros z occ.
   apply prior;destruct(Parameters.old_name p f env z occ)as [sidx ->];apply fresh. }
 apply(Body.point k u m i p f env (mv h(mv g a)) (fresh i) bank2 (Graph.moved h (Graph.moved g laws))).
 - rewrite prior by apply fresh;apply Graph.cap_move,Graph.cap_move,fit.
 - rewrite prior by apply fresh;apply Trace.move,Trace.move,chain.
 - rewrite tail,iy,ix.
   pose proof(transport h _ column)as col.
   rewrite (QueryColumn.column_ren _ _ (bank k) _ _ _ _ (World.fields h))in col.
   exact(QueryColumn.at_point k q _ _ _ x col xx).
Qed.
Print Assumptions from_value.
