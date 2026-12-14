From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FieldChecks FileDecision FileBindings FileClass TreeSpine TreeEncoding RAMCode RAMScope HeadInputs.
From PTSrk.ExplicitPTS.research Require RadixRAMRequestFlow RadixRAMObligationSites RadixRAMRankPlan RadixRAMRankEval RadixRAMSpine RadixRAMPreparedFacts RadixRAMEvents.
Import ListNotations.
Set Implicit Arguments.
Inductive item:=
 |WantSort(p:nat)(proof:code)
 |WantInline(p:nat)(proof:code)(target:nat)(term:tree)
 |WantVirtual(p:nat)(proof:code)(left right:nat)(a b:tree)
 |WantEq(p:nat)(proof:code)(q:nat)(right:tree)
 |WantPaths(p q:nat)(left right:prepared_path).
Definition demand_of s:=match s with WantSort p _=>sort_test p|WantInline p _ q _=>type_test p inline_field(single(RecordRequests.raw_at q))
 |WantVirtual p _ a b _ _=>type_test p inline_field(virtual_product(RecordRequests.raw_at a)(RecordRequests.raw_at b))
 |WantEq p _ q _=>equality(erased_at p)(RecordRequests.raw_at q)|WantPaths p q _ _=>path_test p q end.
Fixpoint rank_weight c:=match c with product_code x y=>S(rank_weight x+rank_weight y)|_=>1 end.
Lemma rank_weight_exact xs c:forall p,RadixRAMRankEval.mass(RadixRAMRankPlan.expression xs p c)=rank_weight c.
Proof. induction c;intros;cbn[RadixRAMRankPlan.expression RadixRAMRankEval.mass rank_weight];now rewrite ?IHc1,?IHc2. Qed.
Definition weight s:=match s with WantSort _ c=>1+rank_weight c|WantInline _ c _ t=>1+rank_weight c+size t
 |WantVirtual _ c _ _ a b=>2+rank_weight c+size a+size b|WantEq _ _ _ _=>1|WantPaths _ _ a b=>1+nodes(trail_node a)+nodes(trail_node b)end.
Definition total:=fold_right(fun s n=>weight s+n)0.
Lemma total_app xs ys:total(xs++ys)=total xs+total ys. Proof. induction xs;cbn[total List.app fold_right];lia. Qed.
Fixpoint proof_items xs p c:=let at_:=child xs p in match c with
 |product_code a b=>proof_items xs(at_ 0)a++proof_items xs(at_ 1)b
 |lambda_code a B b=>proof_items xs(at_ 0)a++proof_items xs(at_ 2)b++[WantSort(at_ 0)a;WantInline(at_ 2)b(at_ 1)B]
 |application_code A B f arg=>proof_items xs(at_ 2)f++proof_items xs(at_ 3)arg++[WantVirtual(at_ 2)f(at_ 0)(at_ 1)A B;WantInline(at_ 3)arg(at_ 0)A]
 |cast_code a b l r=>proof_items xs(at_ 0)a++proof_items xs(at_ 1)b++[WantSort(at_ 1)b;WantInline(at_ 0)a(child xs(at_ 2)0)(fst l);WantEq(at_ 1)b(child xs(at_ 3)0)(fst r);WantPaths(at_ 2)(at_ 3)l r]
 |use_code _ a=>proof_items xs(at_ 0)a
 |_=>[]end.
Lemma trail_head_bound p:size(fst p)<=nodes(trail_node p).
Proof. destruct p;cbn[trail_node fst snd nodes];rewrite raw_length;lia. Qed.
Lemma proof_cost xs c:forall p,total(proof_items xs p c)+2*rank_weight c<=6*nodes(proof_node c).
Proof. induction c;intro p;try destruct name;cbn[proof_items rank_weight proof_node nodes];rewrite ?total_app,?total_app;
 cbn[total fold_right weight];rewrite ?raw_length;
 repeat match goal with IH:forall k,total(proof_items ?xs k ?c)+_<=_ |-context[proof_items ?xs ?p ?c]=>specialize(IH p)end;
 try pose proof(trail_head_bound l);try lia. Qed.
Fixpoint domain_items xs p ds:=match ds with []=>[]|d::rest=>WantSort(child xs p 0)d::domain_items xs(child xs p 1)rest end.
Lemma rank_under c:rank_weight c<=nodes(proof_node c).
Proof. induction c;try destruct name;cbn[rank_weight proof_node nodes];lia. Qed.
Lemma domain_cost xs ds e:forall p,total(domain_items xs p ds)+rank_weight e<=2*nodes(proof_node(nest ds e)).
Proof. induction ds;intro p;cbn[domain_items total fold_right weight nest nodes proof_node].
 - pose proof(rank_under e);lia.
 - pose proof(rank_under a);specialize(IHds(child xs p 1));lia. Qed.
Definition tree_items xs ds e t:=let p:=child xs 0 1 in proof_items xs p(nest ds e)++domain_items xs p ds++
 [WantInline(TreeSpine.position xs p(length ds))e(child xs 0 2)t].
Theorem tree_cost xs ds e t:total(tree_items xs ds e t)<=9*nodes(library_node(next_entry empty_lib(nest ds e)t)).
Proof. unfold tree_items;rewrite !total_app;cbn[total fold_right weight library_node nodes];rewrite raw_length;pose proof(@proof_cost xs(nest ds e)(child xs 0 1));pose proof(@domain_cost xs ds e(child xs 0 1));lia. Qed.
Definition local_items xs p c:=let at_:=child xs p in match c with
 |lambda_code a B b=>[WantSort(at_ 0)a;WantInline(at_ 2)b(at_ 1)B]
 |application_code A B f arg=>[WantVirtual(at_ 2)f(at_ 0)(at_ 1)A B;WantInline(at_ 3)arg(at_ 0)A]
 |cast_code a b l r=>[WantSort(at_ 1)b;WantInline(at_ 0)a(child xs(at_ 2)0)(fst l);WantEq(at_ 1)b(child xs(at_ 3)0)(fst r);WantPaths(at_ 2)(at_ 3)l r]
 |_=>[]end.
Lemma local_map xs D c p h:placed xs p(proof_node c)->scoped_code 0 h c=true->map demand_of(local_items xs p c)=at_node xs D p.
Proof. intros X Sc;unfold at_node;rewrite(known_tag _ _ _ X);destruct c;try destruct name;try reflexivity.
 cbn[scoped_code]in Sc;apply andb_true_iff in Sc as[Id _];apply Nat.ltb_lt in Id;lia. Qed.
Lemma proof_layout xs D c:forall p h,placed xs p(proof_node c)->scoped_code 0 h c=true->
 map demand_of(proof_items xs p c)=flat_map(at_node xs D)(RadixRAMRankPlan.sites(RadixRAMEvents.code_plan xs p c)).
Proof. induction c;intros p h X Sc;pose proof(@local_map xs D _ p h X Sc)as Root;cbn[scoped_code]in Sc;repeat rewrite andb_true_iff in Sc.
 all:cbn[proof_items RadixRAMRankPlan.sites RadixRAMEvents.code_plan RadixRAMEvents.offset];rewrite ?map_app,?map_app,?flat_map_app,?flat_map_app;cbn[flat_map];rewrite ?app_nil_r,<-Root;cbn[local_items].
 all:try reflexivity;try solve[destruct Sc as[Id _];apply Nat.ltb_lt in Id;lia].
 all:repeat match goal with IH:forall p h,placed _ p(proof_node ?c)->scoped_code 0 h ?c=true->_|-context[map demand_of(proof_items _ ?p ?c)]=>first[rewrite(IH p h ltac:(eapply located_child;[exact X|reflexivity])ltac:(tauto))|rewrite(IH p(S h)ltac:(eapply located_child;[exact X|reflexivity])ltac:(tauto))]end;now rewrite ?app_nil_r.
Qed.
Lemma append_global xs file f g:RadixRAMRankPlan.follows f g->RadixRAMRankPlan.follows g(RadixRAMEvents.file_plan xs 0 file)->
 RadixRAMRankPlan.follows f(RadixRAMEvents.file_plan xs 0 file).
Proof. intros First Second;induction Second;[exact First|eapply RadixRAMRankPlan.under_one|eapply RadixRAMRankPlan.under_left|eapply RadixRAMRankPlan.under_right];now apply IHSecond. Qed.
Definition context xs file p c env L:=placed xs p(proof_node c)/\scoped_code 0(length env)c=true/\slots xs p env/\sources xs env L/\
 RadixRAMRankPlan.follows(RadixRAMEvents.code_plan xs p c)(RadixRAMEvents.file_plan xs 0 file).
Definition source_ok xs f p c:=exists env L,context xs f p c env L.
Definition safe xs f s:=match s with WantSort p c=>source_ok xs f p c
 |WantInline p c q t|WantEq p c q t=>source_ok xs f p c/\placed xs q(CompactRecords.raw_node t)
 |WantVirtual p c l r a b=>source_ok xs f p c/\placed xs l(CompactRecords.raw_node a)/\placed xs r(CompactRecords.raw_node b)
 |WantPaths p q l r=>placed xs p(trail_node l)/\placed xs q(trail_node r)end.
Lemma has_source xs file p c env L:context xs file p c env L->source_ok xs file p c. Proof. intro K;now exists env,L. Qed.
Definition kids xs f p c env L:=let left i d:=context xs f(child xs p i)d env L in let right i a d:=context xs f(child xs p i)d(p::env)(store L(length env)(erase a))in match c with
 |product_code a b=>left 0 a/\right 1 a b|lambda_code a _ b=>left 0 a/\right 2 a b|application_code _ _ a b=>left 2 a/\left 3 b
 |cast_code a b _ _=>left 0 a/\left 1 b|use_code _ a=>left 0 a|_=>True end.
Lemma child_context xs file p c env L:framed_region xs->context xs file p c env L->kids xs file p c env L.
Proof.
 intros Frame[X[Scope[Slots[Heads Member]]]];destruct c;cbn[kids];try exact I.
 all:cbn[scoped_code]in Scope;repeat rewrite andb_true_iff in Scope.
 all:try solve[destruct Scope as[Id _];apply Nat.ltb_lt in Id;lia].
 all:split.
 all:unfold context;split;[eapply located_child;[exact X|reflexivity]|split;[cbn[length];tauto|]].
 all:match goal with |- slots _ (child _ _ ?i) _ /\ _=>pose proof(@slot_child xs p _ i env Frame (proj2(proof_form _)) X Slots ltac:(cbn;lia))as Here;cbn[proof_node top increment Nat.eqb Nat.b2n]in Here;split;[exact Here|]end.
 all:split;try exact Heads;try solve[eapply (@sources_push _ _ _ _ _ 0(length env));[exact Heads|exact(@located_child _ _ _ 0 _ X eq_refl)|tauto]].
 all:eapply append_global;[|exact Member];cbn[RadixRAMEvents.code_plan];first[apply RadixRAMRankPlan.under_left,RadixRAMRankPlan.here|apply RadixRAMRankPlan.under_right,RadixRAMRankPlan.here]. Qed.
Lemma proof_safe xs file c:framed_region xs->forall p env L,context xs file p c env L->Forall(safe xs file)(proof_items xs p c).
Proof.
 intros Fr;induction c;intros p env L C;cbn[proof_items];try constructor;try solve[constructor].
 all:pose proof(@child_context xs file p _ env L Fr C)as Kids;cbn[kids]in Kids;destruct C as[X[Sc[Slots[Heads M]]]];cbn[scoped_code]in Sc.
 all:try solve[apply andb_true_iff in Sc as[Id _];apply Nat.ltb_lt in Id;lia].
 all:destruct Kids as[Cl Cr];rewrite ?Forall_app,?Forall_app;split;[eapply IHc1;exact Cl|];first[eapply IHc2;exact Cr|split;[eapply IHc2;exact Cr|]].
 all:repeat match goal with |-Forall _ _=>constructor| |-safe _ _ _=>cbn[safe]| |- _ /\ _=>split end.
 all:try solve[eapply has_source;first[exact Cl|exact Cr]|eapply located_child;[exact X|reflexivity]|eapply located_child;[eapply located_child;[exact X|reflexivity]|reflexivity]]. Qed.
Lemma domain_roots xs ds:forall p,map demand_of(domain_items xs p ds)=map sort_test(RadixRAMSpine.domains xs p(length ds)).
Proof. induction ds;intros;cbn[domain_items RadixRAMSpine.domains map demand_of length];now rewrite ?IHds. Qed.
Lemma tree_layout xs D ds e t:let f:=next_entry empty_lib(nest ds e)t in placed xs 0(library_node f)->scoped_code 0 0(nest ds e)=true->
 map demand_of(tree_items xs ds e t)=RadixRAMRequestFlow.tree_rows xs D(length ds)f.
Proof.
 intros f X Sc;unfold RadixRAMRequestFlow.tree_rows,tree_items;rewrite !map_app,domain_roots,RadixRAMObligationSites.positions.
 set(ps:=RadixRAMRankPlan.sites(RadixRAMEvents.code_plan xs(child xs 0 1)(nest ds e))).
 change(rev(tl(rev(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs 0 f)))))with(rev(tl(rev(([child xs 0 0]++ps)++[0]))));rewrite RadixRAMObligationSites.remove_root.
 pose proof(located_child _ _ _ 0(library_node empty_lib)X eq_refl)as Empty;pose proof(located_child _ _ _ 1(proof_node(nest ds e))X eq_refl)as C.
 assert(No:at_node xs D(child xs 0 0)=[])by(unfold at_node;rewrite(known_tag _ _ _ Empty);reflexivity).
 cbn[List.app flat_map];rewrite No;cbn[List.app];rewrite(@proof_layout xs D(nest ds e)_ 0 C Sc);reflexivity. Qed.
Lemma domain_safe xs file ds e:framed_region xs->forall p env L,context xs file p(nest ds e)env L->
 Forall(safe xs file)(domain_items xs p ds)/\source_ok xs file(TreeSpine.position xs p(length ds))e.
Proof. intro F;induction ds;intros p env L C;[split;[constructor|eapply has_source;exact C]|].
 destruct(@child_context xs file p(nest(a::ds)e)env L F C)as[Cl Cr];destruct(IHds _ _ _ Cr)as[Rest Last0];split.
 - cbn[domain_items];constructor;[eapply has_source;exact Cl|exact Rest].
 - unfold TreeSpine.position;cbn[length];rewrite Nat.iter_succ_r;exact Last0. Qed.
Theorem tree_safe xs ds e t:let f:=next_entry empty_lib(nest ds e)t in framed_region xs->placed xs 0(library_node f)->scoped_code 0 0(nest ds e)=true->
 Forall(safe xs f)(tree_items xs ds e t).
Proof.
 intros f Fr X Sc;pose proof(located_child _ _ _ 1(proof_node(nest ds e))X eq_refl)as P;pose proof(located_child _ _ _ 2(CompactRecords.raw_node t)X eq_refl)as T0.
 assert(C:context xs f(child xs 0 1)(nest ds e)[]blank_bank).
 { unfold context;split;[exact P|split;[exact Sc|split;[|split]]].
   - exact(@slot_child xs 0(library_node f)1 [] Fr(proj2(file_form f))X(no_slots xs)ltac:(cbn;lia)).
   - intros [|i]k H;discriminate.
   - unfold f;cbn[RadixRAMEvents.file_plan];now apply RadixRAMRankPlan.under_right,RadixRAMRankPlan.here. }
 unfold tree_items;rewrite !Forall_app;split;[eapply proof_safe;[exact Fr|exact C]|];destruct(@domain_safe xs f ds e Fr _ _ _ C)as[D0 Last0];split;[exact D0|constructor;[split;assumption|constructor]]. Qed.
Print Assumptions tree_cost.
Print Assumptions tree_layout.
Print Assumptions tree_safe.
