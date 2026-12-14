From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetBits NetAdd RAMInput RAMLayout RAMParents RAMFrameLanes RAMPlacement RAMFileLayout RAMAncestors RAMDeclarations ClosedTarget Paths CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FileClass FileBindings TreeSpine RecordContents PhysicalHeads HeadInputs.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeCosts RadixRAMRankAnswer RadixRAMDispatch RadixRAMSource RadixRAMHeads RadixRAMRankAccess RadixRAMRequestRows RadixRAMRequests RadixRAMRequestFlow RadixRAMRankPlan.
Import ListNotations.
Set Implicit Arguments.
Definition dtab xs file:=file_indices xs(entries file).
Definition observed xs file p:=let D:=dtab xs file in let a:=contents_at xs in contents a(read_rank xs D a)(source xs D p).
Definition truth xs file d:=let D:=dtab xs file in let a:=contents_at xs in test xs D a(read_rank xs D a)d.
Lemma local_agreement xs file p c env L:framed_region xs->RadixRAMTreeCosts.context xs file p c env L->
 observed xs file p=materialize(classifier(plan_code c(length env)L blank_bank)).
Proof. intros Fr[X[Sc[Slots[Heads _]]]];destruct(contents_laws xs)as[R[E P]];assert(G:holds_global xs(dtab xs file)0 blank_bank)by(intros j I;lia).
 eapply (@descriptor_agreement xs(dtab xs file)(contents_at xs)p 0(length env)L blank_bank c);try eassumption.
 eapply (@proof_environment xs(contents_at xs)(dtab xs file)0);try assumption;[reflexivity|].
 intros i k K;destruct(Heads i k K)as(b&g&h&Placed&Scope&Eq);rewrite(E _ _ Placed ltac:(now exists g,h));exact Eq. Qed.
Lemma numeric_agreement xs file p c env L:framed_region xs->RadixRAMTreeCosts.context xs file p c env L->
 demand_rank(observed xs file p)=rank_value(rank_expression(classifier(plan_code c(length env)L blank_bank))).
Proof. intros F C;rewrite rank_shape;now rewrite(@local_agreement _ _ _ _ _ _ F C). Qed.
Lemma present_sort xs file p:truth xs file(sort_test p)=RadixRAMRankAnswer.present(demand_rank(observed xs file p)). Proof. reflexivity. Qed.
Lemma rank_view_normal x:demand_rank(rank_view x)=x. Proof. destruct x;reflexivity. Qed.
Lemma only_rank xs f p g:RadixRAMSource.read_desc p g=source xs(dtab xs f)p->RadixRAMDispatch.simple(RadixRAMSource.shape g)=true->
 observed xs f p=rank_view(demand_rank(observed xs f p)).
Proof. intros Law Kind;unfold observed;rewrite <-Law;destruct g as[k x y];destruct k;cbn in Kind;try discriminate;cbn[RadixRAMSource.read_desc RadixRAMSource.shape];try reflexivity;cbn[contents];now rewrite rank_view_normal. Qed.
Lemma literal_rank r t:demand_value(rank_view r)t=RadixRAMRankAnswer.matches r(is_rank t).
Proof. rewrite demand_value_exact;destruct r as[k|];[|reflexivity];destruct t as[j|j|j|op v u];cbn[rank_view option_map meaning option_tree_eq is_rank RadixRAMRankAnswer.matches];destruct(tree_eq _ _)as[Eq|Ne];try discriminate;try reflexivity;destruct(k=?j)eqn:B;try reflexivity;apply Nat.eqb_eq in B||apply Nat.eqb_neq in B;congruence. Qed.
Lemma inline_truth xs f p q t g:RadixRAMSource.read_desc p g=source xs(dtab xs f)p->RadixRAMDispatch.simple(RadixRAMSource.shape g)=true->placed xs q(CompactRecords.raw_node t)->
 truth xs f(type_test p inline_field(single(raw_at q)))=RadixRAMRankAnswer.matches(demand_rank(observed xs f p))(is_rank t).
Proof. intros D K T;change(demand_value(observed xs f p)(ordinary(contents_at xs)q)=RadixRAMRankAnswer.matches(demand_rank(observed xs f p))(is_rank t));rewrite(proj1(contents_laws xs)q t T);rewrite(@only_rank xs f p g D K)at 1;apply literal_rank. Qed.
Lemma virtual_truth xs f p l r g:RadixRAMSource.read_desc p g=source xs(dtab xs f)p->RadixRAMDispatch.simple(RadixRAMSource.shape g)=true->
 truth xs f(type_test p inline_field(virtual_product(raw_at l)(raw_at r)))=false.
Proof. intros D K;change(demand_value(observed xs f p)(ClosedTarget.node prod_tag (ordinary(contents_at xs)l)(ordinary(contents_at xs)r))=false);rewrite(@only_rank xs f p g D K),literal_rank;destruct(demand_rank _);reflexivity. Qed.
Lemma path_truth xs f p q l r:placed xs p(trail_node l)->placed xs q(trail_node r)->truth xs f(path_test p q)=fst(MarkedCursor.check_paths l r).
Proof. intros X Y;unfold truth,test;rewrite(proj2(proj2(contents_laws xs))_ _ X),(proj2(proj2(contents_laws xs))_ _ Y);unfold path_compare;destruct(MarkedCursor.check_paths l r);reflexivity. Qed.
Lemma rank_mass (xs:list record)(p:nat)c (env:list nat) L:rank_nodes(rank_expression(classifier(plan_code c(length env)L blank_bank)))=RadixRAMTreeCosts.rank_weight c.
Proof. now rewrite <-(@RadixRAMRankPlan.expression_mass xs c p(length env)L blank_bank),RadixRAMTreeCosts.rank_weight_exact. Qed.
Definition issued xs f(j:RadixRAMRequests.job(list bool))(z:RadixRAMTreeCosts.item):=RadixRAMRequests.interpret xs(dtab xs f)(RadixRAMRequests.map_job number j)=RadixRAMTreeCosts.demand_of z.
Lemma paired {A B C}(f:A->C)(g:B->C) l r:map f l=map g r->Forall2(fun x y=>f x=g y)l r.
Proof. revert r;induction l;destruct r;cbn;intros E;try discriminate;constructor;[now injection E as H _|apply IHl;now injection E as _ H]. Qed.
Theorem aligned xs ds e t js:let f:=next_entry empty_lib(nest ds e)t in placed xs 0(library_node f)->scoped_code 0 0(nest ds e)=true->
 map(fun j=>RadixRAMRequests.interpret xs(dtab xs f)(RadixRAMRequests.map_job number j))js=RadixRAMRequestFlow.tree_rows xs(dtab xs f)(length ds)f ->
 Forall2(issued xs f)js(RadixRAMTreeCosts.tree_items xs ds e t).
Proof. intros f Pl Sc Jobs;apply paired;rewrite Jobs;now apply eq_sym,RadixRAMTreeCosts.tree_layout. Qed.
Print Assumptions inline_truth.
Print Assumptions virtual_truth.
Print Assumptions aligned.
