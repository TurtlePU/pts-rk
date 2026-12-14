From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords ParallelJudgments RecordRequests RecordDecision FieldChecks FileDecision FileBindings FileClass TreeSpine.
From PTSrk.ExplicitPTS.research Require RadixRAMEvents RadixRAMScopeRun RadixRAMScopeFacts RadixRAMSourceBank RadixRAMRankPlan.
Import ListNotations.
Set Implicit Arguments.
Lemma positions xs f:RadixRAMSourceBank.expected_sites xs f=rev(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs 0 f)).
Proof. unfold RadixRAMSourceBank.expected_sites,RadixRAMScopeRun.file_facts;f_equal;pose proof(@RadixRAMScopeFacts.annotate_events(RadixRAMEvents.file_plan xs 0 f)[][])as E0;rewrite app_nil_r in E0;cbn[RadixRAMScopeRun.annotate]in E0;rewrite app_nil_r in E0;rewrite E0;cbn[snd];apply RadixRAMRankPlan.row_positions. Qed.
Lemma site_bounds xs t:RadixRAMEvents.covers xs t->Forall(fun p=>p<length xs)(RadixRAMRankPlan.sites t).
Proof.
 induction t as[s|s l IH|s l IH r JH];intros Good;destruct Good as[At X];cbn[RadixRAMEvents.root]in At;pose proof(located_size _ _ _ At);pose proof(nonempty_size(RadixRAMEvents.syntax s));cbn[RadixRAMRankPlan.sites];
 rewrite ?Forall_app,?Forall_app;intuition(auto;try(eapply IH;tauto);try(eapply JH;tauto);try(constructor;[lia|constructor])). Qed.
Lemma expected_bounds xs f:placed xs 0(library_node f)->Forall(fun p=>p<length xs)(RadixRAMSourceBank.expected_sites xs f).
Proof. intro X;rewrite positions;apply Forall_rev,site_bounds,RadixRAMEvents.file_cover,X. Qed.
Definition all_bits xs D a ps:=forallb(physical_bit xs D a)ps.
Lemma proof_sites xs D a c:forall p,placed xs p(proof_node c)->
 (all_bits xs D a(RadixRAMRankPlan.sites(RadixRAMEvents.code_plan xs p c))=true <-> every(physical_bit xs D a)p(nodes(proof_node c))).
Proof.
 induction c;intros p X;
 assert(Fld:forall i y,nth_error(children_of(proof_node ltac:(match type of X with placed _ _ (proof_node ?c)=>exact c end)))i=Some y->placed xs(child xs p i)y)by(intros;eapply located_child;eassumption).
 all:try solve[destruct name;cbn[all_bits RadixRAMRankPlan.sites RadixRAMEvents.code_plan RadixRAMEvents.offset forallb proof_node];rewrite andb_true_r,leaf_check;reflexivity].
 all:unfold all_bits;cbn[RadixRAMRankPlan.sites RadixRAMEvents.code_plan RadixRAMEvents.offset];rewrite ?forallb_app,?forallb_app;cbn[forallb];rewrite andb_true_r;fold(all_bits xs D a);rewrite ?andb_true_iff,?andb_true_iff.
 - rewrite (leaf_check _ _ _);reflexivity.
 - rewrite(IHc1 _ (Fld 0(proof_node c1)eq_refl)),(IHc2 _ (Fld 1(proof_node c2)eq_refl)),(two _ _ _ _ _ _ X);unfold field_checked;tauto.
 - rewrite(IHc1 _ (Fld 0(proof_node c1)eq_refl)),(IHc2 _ (Fld 2(proof_node c2)eq_refl)),(three _ _ _ _ _ _ _ X);unfold field_checked;pose proof(trivial_raw _ D a _ _ (Fld 1(raw_node B)eq_refl));tauto.
 - rewrite(IHc1 _ (Fld 2(proof_node c1)eq_refl)),(IHc2 _ (Fld 3(proof_node c2)eq_refl)),(four _ _ _ _ _ _ _ _ X);unfold field_checked;pose proof(trivial_raw _ D a _ _ (Fld 0(raw_node A)eq_refl));pose proof(trivial_raw _ D a _ _ (Fld 1(raw_node B)eq_refl));tauto.
 - rewrite(IHc1 _ (Fld 0(proof_node c1)eq_refl)),(IHc2 _ (Fld 1(proof_node c2)eq_refl)),(four _ _ _ _ _ _ _ _ X);unfold field_checked;pose proof(trivial_path _ D a _ _ (Fld 2(trail_node l)eq_refl));pose proof(trivial_path _ D a _ _ (Fld 3(trail_node r)eq_refl));tauto.
 - rewrite(IHc _ (Fld 0(proof_node c)eq_refl)),(one _ _ _ _ _ X);unfold field_checked;tauto. Qed.
Theorem file_sites xs D a f:forall p,placed xs p(library_node f)->
 (all_bits xs D a(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs p f))=true <-> every(physical_bit xs D a)p(nodes(library_node f))).
Proof.
 induction f as[|older IH c t];intros p X;unfold all_bits;cbn[RadixRAMRankPlan.sites RadixRAMEvents.file_plan RadixRAMEvents.offset];rewrite ?forallb_app,?forallb_app;cbn[forallb];rewrite andb_true_r;fold(all_bits xs D a);rewrite ?andb_true_iff,?andb_true_iff.
 - rewrite (leaf_check _ _ _);reflexivity.
 - pose proof(located_child _ _ _ 0(library_node older)X eq_refl)as L;pose proof(located_child _ _ _ 1(proof_node c)X eq_refl)as R;pose proof(located_child _ _ _ 2(raw_node t)X eq_refl)as T0.
   rewrite (IH _ L),(@proof_sites xs D a c _ R),(three _ _ _ _ _ _ _ X);unfold field_checked;pose proof(trivial_raw _ D a _ _ T0);tauto. Qed.
Lemma remove_root {A}(xs:list A)x:rev(tl(rev(xs++[x])))=xs.
Proof. rewrite rev_app_distr;change(rev(rev xs)=xs);apply rev_involutive. Qed.
Lemma scratch_tail xs D a p ds e t:placed xs 0(library_node(next_entry empty_lib(TreeSpine.nest ds e)t))->p=child xs 0 1->
 all_bits xs D a (rev(tl(RadixRAMSourceBank.expected_sites xs(next_entry empty_lib(TreeSpine.nest ds e)t))))=
 forallb(physical_bit xs D a)(seq p(ends xs p-p)).
Proof. intros X ->;rewrite positions.
 set(positions:=RadixRAMRankPlan.sites(RadixRAMEvents.code_plan xs(child xs 0 1)(TreeSpine.nest ds e))).
 change(rev(tl(rev(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs 0(next_entry empty_lib(TreeSpine.nest ds e)t))))))with(rev(tl(rev(([child xs 0 0]++positions)++[0])))).
 rewrite remove_root;cbn[List.app].
 pose proof(located_child _ _ _ 0(library_node empty_lib)X eq_refl)as E0;pose proof(located_child _ _ _ 1(proof_node(TreeSpine.nest ds e))X eq_refl)as P.
 assert(Zero:physical_bit xs D a(child xs 0 0)=true)by(unfold physical_bit,at_record,at_node;rewrite(known_tag _ _ _ E0);reflexivity).
 unfold all_bits at 1;cbn[forallb];rewrite Zero;cbn[andb];apply eq_true_iff_eq;rewrite (physical_obligations _ _ _ _ _ P);apply(@proof_sites xs D a(TreeSpine.nest ds e)_ P). Qed.
Print Assumptions proof_sites.
Print Assumptions file_sites.
Print Assumptions scratch_tail.
