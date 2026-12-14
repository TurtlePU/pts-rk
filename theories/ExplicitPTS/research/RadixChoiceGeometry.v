From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector ClosedTarget PRAMNames Intervals.
From PTSrk.ExplicitPTS.research Require RadixChoiceSource RadixChoiceReadback RadixCatalogChoice RadixInternBank RadixGroupOrder.
Import ListNotations.
Set Implicit Arguments.
Definition shown f rs t:=RadixInternKeys.has rs(RadixInternKeys.encode f t)(RadixClassGroups.name f rs t).
Definition safe f t:=Forall(fun z=>token_word z<2^f)(prefix t).
Lemma known f rs entries:Forall2(RadixClassGroups.aligned f rs)entries(map(fun z=>RadixClassGroups.name f rs(fst z))entries)->
 Forall(shown f rs)(map (@fst tree nat)entries).
Proof. induction entries as[|[u p]xs IH];intros All;[constructor|];inversion All;subst;constructor;[assumption|apply IH;assumption]. Qed.
Lemma in_group t p u:In u(RadixGroupOrder.keys(RadixCatalog.group_roots(OccurrenceViews.roots t p)))<->
 In u(RadixInternBank.roots t).
Proof. rewrite RadixGroupOrder.directory_order,<-in_rev,nodup_In,(RadixInternBank.source_roots t p);reflexivity. Qed.
Lemma class_info f rs cap t p:RadixForestCatalog.admissible f rs cap(t,p)->
 forall u,In u(RadixGroupOrder.keys(RadixCatalog.group_roots(OccurrenceViews.roots t p)))->shown f rs u /\safe f u.
Proof. intros[N[S _]] u U;apply in_group in U;split.
 - unfold RadixForestCatalog.names in N;pose proof(@known _ _ _ N)as All;rewrite <-(RadixInternBank.source_roots t p)in All;
   exact(proj1(Forall_forall _ _)All _ U).
 - exact(proj1(Forall_forall _ _)(@RadixInternBank.subtree_fields _ _ S)_ U). Qed.
Lemma faithful f m rs x y:RadixInternKeys.valid f m rs->shown f rs x->shown f rs y->safe f x->safe f y->
 (RadixClassGroups.name f rs x=RadixClassGroups.name f rs y <->x=y).
Proof. intros V X Y SX SY;rewrite <-(@RadixInternKeys.encoding_exact f x y SX SY);symmetry;exact(@RadixInternKeys.unique f m rs V _ _ _ _ X Y). Qed.
Lemma inject_list {A B}(fn:A->B)(xs:list A):NoDup xs->(forall a b,In a xs->In b xs->fn a=fn b->a=b)->NoDup(map fn xs).
Proof. induction 1 as[|a xs N Dup IH];intro F;constructor.
 - intros H;apply in_map_iff in H as[b[E B0]];apply N;assert(a=b)by(apply F;[now left|now right|congruence]);congruence.
 - apply IH;intros x y X Y E;apply F;auto;now right. Qed.
Definition groups t p:=RadixCatalog.group_roots(OccurrenceViews.roots t p).
Definition keys f rs t p:=map(RadixCatalogChoice.group_key f rs)(groups t p).
Lemma encoded f rs t p:keys f rs t p=map(RadixClassGroups.name f rs)(RadixGroupOrder.keys(groups t p)).
Proof. unfold keys,RadixGroupOrder.keys,RadixCatalogChoice.group_key;now rewrite map_map. Qed.
Lemma labels f m rs cap t p:RadixInternKeys.valid f m rs->RadixForestCatalog.admissible f rs cap(t,p)->
 NoDup(keys f rs t p) /\Forall(fun k=>length k=f)(keys f rs t p).
Proof. intros V OK;rewrite encoded;split.
 - apply inject_list;[apply RadixGroupOrder.keys_unique|];intros a b A B E;destruct(@class_info f rs cap t p OK a A)as[X XS],(@class_info f rs cap t p OK b B)as[Y YS].
   apply(proj1(@faithful f m rs a b V X Y XS YS)),E.
 - apply Forall_map,Forall_forall;intros a A;destruct(@class_info f rs cap t p OK a A)as[X _];eapply RadixInternTree.id_length;[exact V|exact X]. Qed.
Lemma some_keys xs:NoDup(xs:list(list bool))->NoDup(None::map (@Some(list bool))xs).
Proof. intro H;constructor;[intro A;apply in_map_iff in A as[x[D _]];discriminate|apply inject_list;[exact H|intros;congruence]]. Qed.
Lemma row_width_from_keys f rs:Forall(RadixChoiceReadback.key_width f)(map fst rs)->Forall(RadixChoiceIndex.width f)rs.
Proof. rewrite Forall_map;apply Forall_impl;intros[k n];exact(fun x=>x). Qed.
Lemma table_valid f m rs pin cap entries:RadixInternKeys.valid f m rs->Forall(RadixForestCatalog.admissible f rs cap)entries->
 let xs:=RadixChoiceSource.records f rs pin entries in Forall(RadixChoiceBuild.width_ok f)xs /\Forall(fun z=>NoDup(map fst(snd z)))xs.
Proof. intros V All;induction All as[|[t p]es A All [LW Strong]];[split;constructor|].
 destruct(@labels f m rs cap t p V A)as[Unique L];destruct(RadixCatalogChoice.fields f rs t p pin)as[K _].
 assert(Fields:map fst(RadixForestRun.directory_contents f rs t p pin)=None::map (@Some(list bool))(keys f rs t p)).
 { rewrite K;unfold keys;rewrite map_map;reflexivity. }
 split;constructor;try assumption.
 - unfold RadixChoiceBuild.width_ok;cbn[snd];apply row_width_from_keys;rewrite Fields;constructor;[exact I|];rewrite Forall_map;exact L.
 - cbn[snd];rewrite Fields;apply some_keys,Unique. Qed.
Lemma size_rows f rs pin t p:length(RadixForestRun.directory_contents f rs t p pin)=S(length(groups t p)).
Proof. pose proof(f_equal (@length(option(list bool)))(proj1(RadixCatalogChoice.fields f rs t p pin)))as E;now rewrite length_map,length_cons,length_map in E. Qed.
Lemma next_dir f rs pin es:forall start u t p,nth_error es u=Some(t,p)->
 let before:=RadixChoiceBuild.mass(firstn u (RadixChoiceSource.records f rs pin es))in
 nth_error(RadixCatalog.directory start es)u=Some(start+before,groups t p).
Proof. induction es as[|[a s]es IH];intros start [|u] t p E;try discriminate;cbn[nth_error]in E.
 - injection E as <- <-;cbn[firstn RadixChoiceBuild.mass fold_right];now rewrite Nat.add_0_r.
 - specialize(IH (start+S(length(groups a s)))u t p E);cbn[RadixCatalog.directory nth_error]in *;cbn[RadixChoiceSource.records map firstn RadixChoiceBuild.mass fold_right snd];
   fold(RadixChoiceSource.records f rs pin es);fold(RadixChoiceBuild.mass(firstn u(RadixChoiceSource.records f rs pin es)));
   rewrite size_rows,Nat.add_assoc;exact IH. Qed.
Print Assumptions table_valid.
Print Assumptions next_dir.
