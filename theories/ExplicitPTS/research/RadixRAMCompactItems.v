From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FileClass FileBindings HeadInputs.
From PTSrk.ExplicitPTS.research Require RadixRAMJobCodes RadixRAMTreeCosts RadixRAMRankPlan RadixRAMRequests RadixRAMEvents.
Import ListNotations.
Set Implicit Arguments.
Inductive item:=ordinary(v:RadixRAMTreeCosts.item)|shared(owner id arg:nat)(proof:code).
Definition job v:=match v with ordinary r=>match r with
 |RadixRAMTreeCosts.WantSort p _=>RadixRAMRequests.sort p
 |RadixRAMTreeCosts.WantInline p _ q _=>RadixRAMRequests.inline p q
 |RadixRAMTreeCosts.WantVirtual p _ a b _ _=>RadixRAMRequests.virtual p a b
 |RadixRAMTreeCosts.WantEq p _ q _=>RadixRAMRequests.equal p q
 |RadixRAMTreeCosts.WantPaths p q _ _=>RadixRAMRequests.paths p q end
 |shared p i a _=>RadixRAMRequests.shared p i a end.
Definition weight v:=match v with ordinary r=>RadixRAMTreeCosts.weight r|shared _ _ _ a=>1+RadixRAMTreeCosts.rank_weight a end.
Definition total:=fold_right(fun x n=>weight x+n)0.
Lemma total_app xs ys:total(xs++ys)=total xs+total ys. Proof. induction xs;cbn[total List.app fold_right];lia. Qed.
Definition local xs p c:=match c with use_code id a=>[shared p id(child xs p 0)a]|_=>map ordinary(RadixRAMTreeCosts.local_items xs p c)end.
Fixpoint proof_items xs p c:=let at_:=child xs p in let here:=local xs p c in match c with
 |product_code a b=>proof_items xs(at_ 0)a++proof_items xs(at_ 1)b++here
 |lambda_code a _ b=>proof_items xs(at_ 0)a++proof_items xs(at_ 2)b++here
 |application_code _ _ a b=>proof_items xs(at_ 2)a++proof_items xs(at_ 3)b++here
 |cast_code a b _ _=>proof_items xs(at_ 0)a++proof_items xs(at_ 1)b++here
 |use_code _ a=>proof_items xs(at_ 0)a++here|_=>here end.
Fixpoint file_items xs p f:=match f with empty_lib=>[]|next_entry older c T=>file_items xs(child xs p 0)older++proof_items xs(child xs p 1)c++[ordinary(RadixRAMTreeCosts.WantInline(child xs p 1)c(child xs p 2)T)]end.
Lemma local_job xs p c:placed xs p(proof_node c)->map job(local xs p c)=RadixRAMJobCodes.native xs p.
Proof. intro X;unfold RadixRAMJobCodes.native;rewrite(known_tag _ _ _ X);destruct c;try destruct name;reflexivity. Qed.
Lemma proof_jobs xs c:forall p,placed xs p(proof_node c)->map job(proof_items xs p c)=flat_map(RadixRAMJobCodes.native xs)(RadixRAMRankPlan.sites(RadixRAMEvents.code_plan xs p c)).
Proof. induction c;intros p X;pose proof(@local_job xs p _ X)as Root;cbn[proof_items RadixRAMRankPlan.sites RadixRAMEvents.code_plan RadixRAMEvents.offset];
 rewrite ?map_app,?map_app,?flat_map_app,?flat_map_app;cbn[flat_map];rewrite ?app_nil_r,<-Root;try reflexivity.
 all:repeat match goal with IH:forall k,placed _ k(proof_node ?c)->_ |-context[map _ (proof_items _ ?p ?c)]=>rewrite(IH p ltac:(eapply located_child;[exact X|reflexivity]))end;try now rewrite ?app_assoc. cbn[local RadixRAMTreeCosts.local_items map];now rewrite app_nil_r. Qed.
Theorem file_jobs xs f:forall p,placed xs p(library_node f)->map job(file_items xs p f)=flat_map(RadixRAMJobCodes.native xs)(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs p f)).
Proof. induction f as[|older IH c T];intros p X.
 - cbn [file_items RadixRAMRankPlan.sites RadixRAMEvents.file_plan RadixRAMEvents.offset flat_map];unfold RadixRAMJobCodes.native;now rewrite(known_tag _ _ _ X).
 - pose proof(located_child _ _ _ 0(library_node older)X eq_refl)as Old;pose proof(located_child _ _ _ 1(proof_node c)X eq_refl)as Code.
   cbn[file_items RadixRAMRankPlan.sites RadixRAMEvents.file_plan RadixRAMEvents.offset];rewrite !flat_map_app,!map_app;cbn[flat_map];rewrite app_nil_r,(IH _ Old),(@proof_jobs xs c _ Code).
   assert(Root:RadixRAMJobCodes.native xs p=[RadixRAMRequests.inline(child xs p 1)(child xs p 2)])by(unfold RadixRAMJobCodes.native;rewrite(known_tag _ _ _ X);reflexivity).
   rewrite Root;now rewrite ?app_assoc. Qed.
Lemma proof_cost xs c:forall p,total(proof_items xs p c)+2*RadixRAMTreeCosts.rank_weight c<=8*nodes(proof_node c).
Proof. induction c;intro p;try destruct name;cbn[proof_items local RadixRAMTreeCosts.local_items RadixRAMTreeCosts.rank_weight proof_node nodes];
 rewrite ?total_app,?total_app;cbn[map total fold_right weight RadixRAMTreeCosts.weight];rewrite ?raw_length;
 repeat match goal with IH:forall k,total(proof_items ?xs k ?c)+_<=_ |-context[proof_items ?xs ?p ?c]=>specialize(IH p)end;
 try pose proof(RadixRAMTreeCosts.trail_head_bound l);lia. Qed.
Theorem file_cost xs f:forall p,total(file_items xs p f)<=10*nodes(library_node f).
Proof. induction f as[|older IH c T];intro p;[cbn;lia|cbn[file_items];rewrite !total_app;specialize(IH(child xs p 0));pose proof(@proof_cost xs c(child xs p 1));cbn[total fold_right weight RadixRAMTreeCosts.weight library_node nodes];rewrite raw_length;lia]. Qed.
Definition context xs file g G p c env L:=g<=CompactScope.entries file /\holds_global xs(file_indices xs(CompactScope.entries file))g G/\
 placed xs p(proof_node c)/\scoped_code g(length env)c=true/\slots xs p env/\sources xs env L/\
 RadixRAMRankPlan.follows(RadixRAMEvents.code_plan xs p c)(RadixRAMEvents.file_plan xs 0 file).
Definition source_ok xs file p c:=exists g G env L,context xs file g G p c env L.
Definition safe xs file it:=match it with
 |shared owner id p c=>id<CompactScope.entries file /\source_ok xs file p c/\(exists u,placed xs(statement_pos(file_indices xs(CompactScope.entries file))id)(raw_node u))/\placed xs owner(proof_node(use_code id c))
 |ordinary item=>match item with
 |RadixRAMTreeCosts.WantSort p c=>source_ok xs file p c
 |RadixRAMTreeCosts.WantInline p c q t|RadixRAMTreeCosts.WantEq p c q t=>source_ok xs file p c/\placed xs q(raw_node t)
 |RadixRAMTreeCosts.WantVirtual p c l r a b=>source_ok xs file p c/\placed xs l(raw_node a)/\placed xs r(raw_node b)
 |RadixRAMTreeCosts.WantPaths p q l r=>placed xs p(trail_node l)/\placed xs q(trail_node r)end end.
Lemma has_source xs file g G p c env L:context xs file g G p c env L->source_ok xs file p c.
Proof. intro H;now exists g,G,env,L. Qed.
Definition kids xs f g G p c env L:=let left i d:=context xs f g G(child xs p i)d env L in let right i a d:=context xs f g G(child xs p i)d(p::env)(store L(length env)(erase a))in match c with
 |product_code a b=>left 0 a/\right 1 a b|lambda_code a _ b=>left 0 a/\right 2 a b|application_code _ _ a b=>left 2 a/\left 3 b
 |cast_code a b _ _=>left 0 a/\left 1 b|use_code _ a=>left 0 a|_=>True end.
Lemma children xs file g G p c env L:framed_region xs->context xs file g G p c env L->kids xs file g G p c env L.
Proof. intros Frame[Limit[Global[X[Scope[Slots[Heads Member]]]]]];destruct c;cbn[kids];try exact I.
 all:cbn[scoped_code]in Scope;repeat rewrite andb_true_iff in Scope.
 1-4:split.
 all:unfold context;split;[exact Limit|];split;[exact Global|split;[eapply located_child;[exact X|reflexivity]|split;[cbn[length];tauto|]]].
 all:match goal with |- slots _ (child _ _ ?i) _ /\ _=>pose proof(@slot_child xs p _ i env Frame (proj2(proof_form _)) X Slots ltac:(cbn;lia))as Here;cbn[proof_node top increment Nat.eqb Nat.b2n]in Here;split;[exact Here|]end.
 all:split;try exact Heads;try solve[eapply (@sources_push _ _ _ _ _ g(length env));[exact Heads|exact(@located_child _ _ _ 0 _ X eq_refl)|tauto]].
 all:eapply RadixRAMTreeCosts.append_global;[|exact Member];cbn[RadixRAMEvents.code_plan];first[apply RadixRAMRankPlan.under_left,RadixRAMRankPlan.here|apply RadixRAMRankPlan.under_right,RadixRAMRankPlan.here|apply RadixRAMRankPlan.under_one,RadixRAMRankPlan.here]. Qed.
Lemma proof_safe xs file g G c:framed_region xs->forall p env L,context xs file g G p c env L->Forall(safe xs file)(proof_items xs p c).
Proof. intro Frame;induction c;intros p env L C;cbn[proof_items];try solve[destruct name;constructor|constructor].
 all:pose proof(@children xs file g G p _ env L Frame C)as Kids;cbn[kids]in Kids;destruct C as[Limit[Global[X[Sc[Slots[Heads M]]]]]];cbn[scoped_code]in Sc.
 all:try solve[rewrite Forall_app;split;[eapply IHc;exact Kids|];constructor;[|constructor];cbn[safe];split;[apply andb_true_iff in Sc as[Id _];apply Nat.ltb_lt in Id;lia|];split;[eapply has_source;exact Kids|split;[eexists;apply Global;apply Nat.ltb_lt;apply andb_true_iff in Sc;tauto|exact X]]].
 all:destruct Kids as[Cl Cr];rewrite !Forall_app;split;[eapply IHc1;exact Cl|];split;[eapply IHc2;exact Cr|];cbn[local RadixRAMTreeCosts.local_items map].
 all:repeat match goal with |-Forall _ _=>constructor| |-safe _ _ _=>cbn[safe]| |- _ /\ _=>split end.
 all:try solve[eapply has_source;first[exact Cl|exact Cr]|eapply located_child;[exact X|reflexivity]|eapply located_child;[eapply located_child;[exact X|reflexivity]|reflexivity]]. Qed.
Lemma file_safe_at xs file f:framed_region xs->forall p,CompactScope.entries f<=CompactScope.entries file->placed xs p(library_node f)->slots xs p[]->addresses xs(file_indices xs(CompactScope.entries file))p f->scoped_file f=true->
 RadixRAMRankPlan.follows(RadixRAMEvents.file_plan xs p f)(RadixRAMEvents.file_plan xs 0 file)->Forall(safe xs file)(file_items xs p f).
Proof. intro Fr;induction f as[|older IH c T];intros p Limit X Slots Add Sc Part;[constructor|].
 assert(Older:CompactScope.entries older<=CompactScope.entries file)by(cbn[CompactScope.entries]in Limit;lia).
 pose proof(located_child _ _ _ 0(library_node older)X eq_refl)as Old;pose proof(located_child _ _ _ 1(proof_node c)X eq_refl)as C;pose proof(located_child _ _ _ 2(raw_node T)X eq_refl)as R.
 pose proof(@slot_child xs p _ 0 [] Fr(proj2(file_form _))X Slots ltac:(cbn;lia))as S0;pose proof(@slot_child xs p _ 1 [] Fr(proj2(file_form _))X Slots ltac:(cbn;lia))as S1;cbn[library_node top increment Nat.eqb Nat.b2n]in S0,S1.
 pose proof(@earlier _ _ _ _ _ _ Add)as A0;change(addresses xs(file_indices xs(CompactScope.entries file))(child xs p 0)older)in A0;cbn[scoped_file]in Sc;apply andb_true_iff in Sc as[Sc _];apply andb_true_iff in Sc as[So Sc].
 assert(PL:RadixRAMRankPlan.follows(RadixRAMEvents.file_plan xs(child xs p 0)older)(RadixRAMEvents.file_plan xs 0 file))by(eapply RadixRAMTreeCosts.append_global;[|exact Part];apply RadixRAMRankPlan.under_left,RadixRAMRankPlan.here).
 assert(PR:RadixRAMRankPlan.follows(RadixRAMEvents.code_plan xs(child xs p 1)c)(RadixRAMEvents.file_plan xs 0 file))by(eapply RadixRAMTreeCosts.append_global;[|exact Part];apply RadixRAMRankPlan.under_right,RadixRAMRankPlan.here).
 assert(Ctx:context xs file (CompactScope.entries older)(declarations older)(child xs p 1)c[]blank_bank).
 { split;[exact Older|];split;[eapply known_entries;eassumption|split;[exact C|split;[exact Sc|split;[exact S1|split;[intros i k N;destruct i;discriminate|exact PR]]]]]. }
 cbn[file_items];rewrite !Forall_app;split;[apply IH;assumption|split;[eapply proof_safe;[exact Fr|exact Ctx]|constructor;[split;[eapply has_source;exact Ctx|exact R]|constructor]]]. Qed.
Theorem file_safe xs file:framed_region xs->placed xs 0(library_node file)->scoped_file file=true->Forall(safe xs file)(file_items xs 0 file).
Proof. intros Fr Pl Sc;eapply file_safe_at;[exact Fr|apply Nat.le_refl|exact Pl|constructor|intros j J;reflexivity|exact Sc|constructor]. Qed.
Print Assumptions file_jobs.
Print Assumptions file_cost.
Print Assumptions file_safe.
