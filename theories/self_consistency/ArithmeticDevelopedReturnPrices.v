(** Only a literal lambda returned by the actual beta step can demand
    a product pair. The rank observer exposes both numerical fields at
    that exact result. No query about a previously neutral operand is
    needed to answer this return. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticUniformLambdaView ArithmeticUniformStampObservers ArithmeticRankedCompactRows ArithmeticUniformRankedNodes
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource
 ArithmeticParallelPassObservation ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticDevelopedReturnPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation parts:=ArithmeticUniformLambdaView.parts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation asked:=ArithmeticFusedOccurrenceCopyRoot.requested. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers. Local Abbreviation lam:=(binary TLam). Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition from_view G p d n u a g hf A B al bl ag bg dom ah bh i j (root:derives G(row p d n u a g hf))(eq:derives G(Eq u(lam A B)))
 (v:derives G(parts p d n A B a g al bl ag bg dom ah bh))(left:derives G(Eq dom i))(right:derives G(Eq bg j)):derives G(read(pars p)n u a i j).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyRoot.point G true(pars p)n(lam A B)_ u a i j eq(and_left _ _ _ v)).
 eapply(ArithmeticFusedOccurrenceCopyCanonicalQuery.write_at G p n A B g dom al bl d ag ah bg bh i j).
 - exact(ArithmeticRankedCompactRows.field G (pars p) d n u a g hf 4(and_left _ _ _ root)).
 - eapply and_left;eapply and_left;eapply and_right;exact v.
 - eapply and_left;eapply and_left;do 2 eapply and_right;exact v.
 - exact left.
 - exact right.
Qed.
Definition prices G p d n t l g i j:=forall J f A B al bl ag bg dom ah bh,mv G J f->derives J(Eq(rn f t)(lam A B))->
 derives J(parts(ren f p)(rn f d)(rn f n)A B(rn f l)(rn f g)al bl ag bg dom ah bh)->derives J(And(Eq dom(rn f i))(Eq bg(rn f j))).
Theorem asked_at G p d n t l g hf i j (mp:derives G(models p))(root:derives G(row p d n t l g hf))(compare:prices G p d n t l g i j):
 derives G(asked true(pars p)n t l i j).
Proof.
 apply imp_intro;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?C) _=>pose(f:=fun j=>2+j);pose(m0:=ArithmeticSourceModelWitnesses.under_block 2 (shape true t::G)t A);
 pose(m:=fun X (v:derives G X)=>m0 X(under _ _ _ v));pose(eq:=here C A)end.
 rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose proof(m _ root)as rs;rewrite ArithmeticUniformStampObservers.row_ren in rs.
 pose(rt:=ArithmeticUniformLambdaView.move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)eq rs).
 eapply(ArithmeticUniformLambdaView.observe _ (ren f p)(rn f d)(rn f n)(Var 1)(Var 0)(rn f l)(rn f g)(rn f hf)_ ltac:(lift m mp ArithmeticUniformStampObservers.models_ren)rt).
 intros J k al bl ag bg dom ah bh more v;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(fk:=fun i=>k(f i)). pose(both:=join _ _ _ _ _ m more).
 pose proof(more (Eq (rn f t)(lam (Var 1)(Var 0))) eq)as e0;cbn [rename_formula]in e0;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in e0.
 assert(rp:forall idx,ren k(ren f p)idx=ren fk p idx)by(intro idx;exact(rename_term_comp (p idx) k f)).
 change(derives J(parts(ren k(ren f p))(rn k(rn f d))(rn k(rn f n))(rn k(Var 1))(rn k(Var 0))(rn k(rn f l))(rn k(rn f g))al bl ag bg dom ah bh))in v.
 pose proof(both _ root)as root0;rewrite ArithmeticUniformStampObservers.row_ren in root0.
 assert(recast:parts(ren k(ren f p))(rn k(rn f d))(rn k(rn f n))(rn k(Var 1))(rn k(Var 0))(rn k(rn f l))(rn k(rn f g))al bl ag bg dom ah bh =
 parts(ren fk p)(rn fk d)(rn fk n)(rn k(Var 1))(rn k(Var 0))(rn fk l)(rn fk g)al bl ag bg dom ah bh).
 {repeat rewrite rename_term_comp;unfold parts,ArithmeticUniformStampObservers.row,ArithmeticUniformStampObservers.rank_size,ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.ceiling_size;
  cbv beta iota delta [ArithmeticUniformStampObservers.rank_size ArithmeticUniformStampObservers.guard_size ArithmeticUniformStampObservers.ceiling_size];repeat rewrite rp;reflexivity. }
 rewrite recast in v.
 pose(values:=compare J fk _ _ al bl ag bg dom ah bh both e0 v).
 pose(answer:=from_view J(ren fk p)(rn fk d)(rn fk n)(rn fk t)(rn fk l)(rn fk g)(rn fk hf)_ _ al bl ag bg dom ah bh(rn fk i)(rn fk j)root0 e0 v(and_left _ _ _ values)(and_right _ _ _ values)).
 repeat rewrite rename_term_comp.
 erewrite ArithmeticFusedOccurrenceCopyInterface.reading_ext;[exact answer|intros [|[|[|k0]]]].
 - change(rn k(rn f(rank p))=rank(ren fk p));rewrite rename_term_comp,ArithmeticUniformStampObservers.rank_ren;reflexivity.
 - exact(rename_term_comp(p 4) k f).
 - exact(rename_term_comp(p 3) k f).
 - change(rn k(rn f(Succ(p 1)))=Succ(rn fk(p 1)));rewrite rename_term_comp;reflexivity.
Qed.
Definition compares G Q p d n old mark t l g:=forall J f i j,mv G J f->derives J(Le i(rank(ren f p)))->derives J(Le j(rank(ren f p)))->
 derives J(key Q true(ren f p)(rn f n)(rn f old)(rn f mark)i j)->prices J(ren f p)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)i j.
Theorem returns G Q p d n old mark t l g hf (mp:derives G(models p))(root:derives G(row p d n t l g hf))(prices0:compares G Q p d n old mark t l g):
 derives G(answers Q p n old mark t l).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros J f i j m bi bj key0.
 eapply asked_at;[lift m mp ArithmeticUniformStampObservers.models_ren|lift m root ArithmeticUniformStampObservers.row_ren|exact(prices0 J f i j m bi bj key0)].
Qed.
End ArithmeticDevelopedReturnPrices.
Print Assumptions ArithmeticDevelopedReturnPrices.returns.
