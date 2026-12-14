From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetBits NetAdd RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations ClosedTarget Paths CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FileClass FileBindings RecordContents PhysicalHeads HeadInputs RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixRAMCompactItems RadixRAMTreeFacts RadixRAMTreeCosts RadixRAMTreeScalar RadixRAMRequestRows RadixRAMRequestFlow RadixRAMRankAnswer RadixRAMRankPlan RadixRAMRankEval RadixRAMRankAccess RadixRAMSourceBank RadixRAMSource RadixRAMDispatch RadixRAMCast RadixRAMHeads RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma agreement xs file p c g G env L:framed_region xs->RadixRAMCompactItems.context xs file g G p c env L->
 RadixRAMTreeFacts.observed xs file p=materialize(classifier(plan_code c(length env)L G)).
Proof. intros Fr[Limit[Glob[X[Sc[Slots[Heads _]]]]]];destruct(contents_laws xs)as[R[E P]].
 eapply(@descriptor_agreement xs(RadixRAMTreeFacts.dtab xs file)(contents_at xs)p g(length env)L G c);try eassumption.
 eapply(@proof_environment xs(contents_at xs)(RadixRAMTreeFacts.dtab xs file)g);try assumption;[reflexivity|].
 intros i k K;destruct(Heads i k K)as(b&k0&h&Placed&Scope&Eq);rewrite(E _ _ Placed ltac:(now exists k0,h));exact Eq. Qed.
Lemma rank_agrees xs file p c g G env L:framed_region xs->RadixRAMCompactItems.context xs file g G p c env L->
 demand_rank(RadixRAMTreeFacts.observed xs file p)=rank_value(rank_expression(classifier(plan_code c(length env)L G))).
Proof. intros Fr C;rewrite rank_shape;now rewrite(@agreement xs file p c g G env L Fr C). Qed.
Lemma occupied w rs raw src hd ps f p c:let xs:=map I.decoded rs in RadixRAMTreeScalar.banks w rs raw src hd ps f->RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMRequestRows.sized w p->RadixRAMSourceBank.occupied p src.
Proof. intros xs B[g[G[env[L[Limit[Glob[X[Sc[Slots[Heads Member]]]]]]]]]]Sz;destruct B as[M U C H So[Widths Ids] Dm Fr].
 destruct(@RadixRAMTreeScalar.address w rs p _ C Sz X)as[Wp _];apply(Dm p Wp).
 assert(P:In(number p)(map number ps))by(rewrite Ids;apply RadixRAMRankPlan.listed;eapply RadixRAMRankPlan.followed_sites;[exact Member|apply RadixRAMRankPlan.proof_site]).
 apply in_map_iff in P as[k[E K]];assert(k=p)by(apply digits_unique;[rewrite Wp;exact(proj1(Forall_forall _ _)Widths _ K)|exact E]);now subst k. Qed.
Theorem numeric {T:Set} w rs raw src hd ps f c p target(o:term RadixRAMRankAnswer.label T):let xs:=map I.decoded rs in
 RadixRAMTreeScalar.banks w rs raw src hd ps f->RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMRequestRows.sized w p->
 (forall t,target=Some t->length t=w/\number t<length rs)->exists n,
 W.path RadixRAMRankAnswer.pos RadixRAMRankAnswer.table(RadixRAMRankAnswer.run(RadixRAMRankAnswer.store raw)(RadixRAMRankAnswer.store src)(RadixRAMRankAnswer.store hd)(RadixRAMRankAnswer.word p)(RadixRAMRankAnswer.request target o))n n
 (RadixRAMRankAnswer.out(RadixRAMRankAnswer.result rs target(demand_rank(RadixRAMTreeFacts.observed xs f(number p))))(RadixRAMRankAnswer.store raw)(RadixRAMRankAnswer.store src)(RadixRAMRankAnswer.store hd)o)/\
 n<=RadixRAMTreeCosts.rank_weight c*(143*w+278).
Proof. intros xs B[g[G[env[L Context]]]] Sz Target;destruct B as[M U Cap Head Source[Widths Domain]Present Frame].
 pose proof(@rank_agrees xs f(number p)c g G env L Frame Context)as Agree;destruct Context as[Limit[Global[X[Sc[Slots[Heads Member]]]]]].
 destruct(@RadixRAMTreeScalar.address w rs p _ Cap Sz X)as[W0 _].
 destruct(@RadixRAMRankAnswer.proof_guard T w rs raw hd src ps f g G c(number p)env L M U Cap Head Source Widths Domain Present Frame Global Slots Heads X Sc Member p target o (conj W0 eq_refl)Target)as[n[Run Cost]].
 exists n;split;[now rewrite Agree|rewrite <-(@RadixRAMRankPlan.expression_mass xs c(number p)(length env)L G),RadixRAMTreeCosts.rank_weight_exact in Cost;exact Cost]. Qed.
Print Assumptions numeric.
Print Assumptions occupied.
