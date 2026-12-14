From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations RAMScopeLanes Paths TheoremFile ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FieldChecks FileDecision FileBindings FileClass.
From PTSrk.ExplicitPTS.research Require Import RadixCompactRowMeaning.
From PTSrk.ExplicitPTS.research Require RadixRAMEvents RadixRAMRankPlan.
Import ListNotations.
Set Implicit Arguments.
Fixpoint post c h L G:=let own:=local_requests c h L G in match c with
 |product_code x y|lambda_code x _ y=>post x h L G++post y(S h)(store L h(erase x))G++own
 |application_code _ _ x y|cast_code x y _ _=>post x h L G++post y h L G++own
 |use_code _ x=>post x h L G++own|_=>own end.
Lemma rotate {A:Type}(x y z:list A):Permutation(x++y++z)(z++x++y).
Proof. rewrite app_assoc;apply Permutation_app_comm. Qed.
Lemma postorder c:forall h L G,Permutation(post c h L G)(obligations(plan_code c h L G)).
Proof. induction c;intros h L G;cbn [post local_requests plan_code obligations];rewrite ?erased_plan,?app_nil_r;try reflexivity.
 - apply Permutation_app;apply IHc1||apply IHc2.
 - eapply Permutation_trans;[apply rotate|cbn[List.app];repeat apply perm_skip;apply Permutation_app;apply IHc1||apply IHc2].
 - eapply Permutation_trans;[apply rotate|cbn[List.app];repeat apply perm_skip;apply Permutation_app;apply IHc1||apply IHc2].
 - eapply Permutation_trans;[apply rotate|cbn[List.app];repeat apply perm_skip;apply Permutation_app;apply IHc1||apply IHc2].
 - destruct(G id)as[| | |[| |]a b];cbn[obligations];(eapply Permutation_trans;[apply Permutation_app_comm|apply perm_skip,IHc]). Qed.
Definition events xs D ps:=flat_map(at_node xs D)ps.
Definition indexes xs p c:=RadixRAMRankPlan.sites(RadixRAMEvents.code_plan xs p c).
Lemma post_layout xs D a g G:framed_region xs->reads_raw xs a->reads_proofs xs a->reads_paths xs a->holds_global xs D g G->
 forall c p h L,environment xs a D p h L c->scoped_code g h c=true->placed xs p(proof_node c)->
 map(demand xs D a)(events xs D(indexes xs p c))=map observation(post c h L G).
Proof. intros F R E P Glob;induction c;intros p h L Env Scope X;
 pose proof(@site xs D a g G F R E P Glob _ p h L Env Scope X)as Root;
 assert(Field:forall i y,nth_error(children_of(proof_node ltac:(match type of X with placed _ _ (proof_node ?c)=>exact c end)))i=Some y->placed xs(child xs p i)y)by(intros;eapply(@located_child _ _ _ _ _ X);assumption);
 cbn[scoped_code]in Scope;repeat rewrite andb_true_iff in Scope;cbn[environment]in Env;repeat match type of Env with _ /\ _=>destruct Env as[? Env]end;
 unfold indexes,events in *;cbn [RadixRAMEvents.code_plan RadixRAMRankPlan.sites RadixRAMEvents.offset post];rewrite ?flat_map_app,?flat_map_app,?map_app,?map_app;cbn[flat_map];rewrite ?app_nil_r,Root;try reflexivity.
 all: repeat match goal with
 | |-context[map _ (flat_map _ (RadixRAMRankPlan.sites(RadixRAMEvents.code_plan _ (child _ _ ?i) ?y)))] =>
   match goal with K:forall p h L,environment _ _ _ p h L y->_ , V:environment _ _ _ (child _ _ i) ?h0 ?L0 y |- _=>
   rewrite(K _ h0 L0 V ltac:(tauto)(Field i(proof_node y)eq_refl))end end;try(now rewrite ?app_assoc).
 all:cbn[local_requests map];now rewrite ?app_nil_r. Qed.
Fixpoint file_post f:=match f with empty_lib=>[]|next_entry older c T=>file_post older++post c 0 blank_bank(declarations older)++[wants_type(classifier(plan_code c 0 blank_bank(declarations older)))inline_field T]end.
Theorem file_order f:Permutation(file_post f)(requests f).
Proof. induction f as[|f IHf proof statement];[constructor|];cbn[file_post requests];set(j:=wants_type(classifier(plan_code proof 0 blank_bank(declarations f)))inline_field statement);
 change(Permutation(file_post f++post proof 0 blank_bank(declarations f)++[j])([j]++obligations(plan_code proof 0 blank_bank(declarations f))++requests f));
 eapply Permutation_trans;[apply rotate|];apply Permutation_app_head;eapply Permutation_trans;[apply Permutation_app_comm|];apply Permutation_app;[apply postorder|exact IHf]. Qed.
Theorem file_layout xs D a:framed_region xs->reads_raw xs a->reads_proofs xs a->reads_paths xs a->(forall p,local_type D p=local_pointer xs p)->
 forall f base,placed xs base(library_node f)->slots xs base[]->addresses xs D base f->scoped_file f=true->
 map(demand xs D a)(events xs D(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs base f)))=map observation(file_post f).
Proof. intros F R E P Loc;induction f as[|f IH c T];intros b X S A V.
 - unfold events;cbn[RadixRAMEvents.file_plan RadixRAMRankPlan.sites RadixRAMEvents.offset flat_map];unfold at_node;rewrite(known_tag _ _ _ X);reflexivity.
 - assert(FC:forall i y,nth_error(children_of(library_node(next_entry f c T)))i=Some y->placed xs(child xs b i)y)by(intros;eapply located_child;eassumption).
   pose proof(FC 0(library_node f)eq_refl)as U;pose proof(FC 1(proof_node c)eq_refl)as Y;pose proof(FC 2(raw_node T)eq_refl)as Z.
   pose proof(slot_child _ _ _ 0 _ F(proj2(file_form _))X S ltac:(cbn;lia))as S0;pose proof(slot_child _ _ _ 1 _ F(proj2(file_form _))X S ltac:(cbn;lia))as S1;
   cbn[library_node top increment Nat.eqb Nat.b2n]in S0,S1;pose proof(earlier _ _ _ _ _ _ A)as B;change(addresses xs D(child xs b 0)f)in B;
   cbn[scoped_file]in V;repeat rewrite andb_true_iff in V;destruct V as[[V Sc] Ty];pose proof(known_entries _ _ _ _ U B)as Glob;
   pose proof(proof_environment _ _ _ _ F E Loc c _ [] blank_bank Y Sc S1(no_bindings a))as Env;
   pose proof(descriptor_agreement _ _ _ _ _ _ _ _ _ F R E Glob Env Sc Y)as Class;
   pose proof(@post_layout xs D a _ _ F R E P Glob c _ _ _ Env Sc Y)as Code;pose proof(IH _ U S0 B V)as Old;
   assert(Own:map(demand xs D a)(at_node xs D b)=
     [observation(wants_type(classifier(plan_code c 0 blank_bank(declarations f)))inline_field T)]).
   { unfold at_node;rewrite(known_tag _ _ _ X);cbn[top library_node map];unfold demand,observation;
     cbn[readback type_mark test value fetch bit_of];unfold direct_agreement in Class;now rewrite Class,(R _ _ Z). }
   unfold events,indexes in *;cbn[RadixRAMEvents.file_plan RadixRAMRankPlan.sites RadixRAMEvents.offset file_post];rewrite !flat_map_app,!map_app;cbn[flat_map];rewrite app_nil_r,Code,Old,Own;now rewrite ?app_assoc. Qed.
Print Assumptions file_layout.
