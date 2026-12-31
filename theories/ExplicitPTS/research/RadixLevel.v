From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import NetAdd PRAMRadix.
From PTSrk.ExplicitPTS.research Require Import RadixOrder RadixGroups SparseViewNames.
Import ListNotations.
Set Implicit Arguments.

(** Keep each site attached to its two half names while sorting. The
    adjacent-change scan emits the site's name directly in sorted order. *)
Fixpoint label_rows {A} (code:A->nat) (xs:list A) (r:nat) :=
  match xs with []=>[]
  | x::rest=>(x,r)::label_rows code rest (next_rank r (code x) (code (hd x rest))) end.

Lemma labels_payload {A} (key:A->nat) xs : forall r,
  map (@fst A nat) (label_rows key xs r)=xs.
Proof. induction xs;cbn;congruence. Qed.

Lemma labels_codes {A} (key:A->nat) xs : forall r,
  map (fun p=>(key (fst p),snd p)) (label_rows key xs r)=scan_groups r (map key xs).
Proof. induction xs as [|x xs IH];intro r;[reflexivity|]. cbn; f_equal;rewrite IH;destruct xs;reflexivity. Qed.

Definition row := (site*(nat*nat))%type.
Definition key_field f (r:row) := pair_word f (snd r).
Definition strip (p:row*nat) := (fst (fst p),snd p).
Definition input_rows (sites:list site) (pair:site->nat*nat) :=
  map (fun s=>(s,pair s)) sites.

Definition label_level (ss:list site) (pair:site->nat*nat) : table :=
  let rows:=input_rows ss pair in let f:=field_width (map snd rows) in
  let key:=key_field f in let sorted:=sorted_values key (2*f) rows in
  map strip (label_rows (value key) sorted 0).

Lemma row_pairs ss pair : map snd (input_rows ss pair) = map pair ss.
Proof. unfold input_rows;rewrite map_map;reflexivity. Qed.

Lemma row_codes ss pair : let xs:=map pair ss in let f:=field_width xs in let key:=key_field f in
  map (value key) (sorted_values key (2*f) (input_rows ss pair))=ordered_codes xs.
Proof.
  intros xs f key; unfold ordered_codes,ordered_pairs;fold f.
  rewrite !numeric_values. unfold input_rows,xs;rewrite !map_map;reflexivity.
Qed.

Lemma level_domains ss pair : Permutation (map fst (label_level ss pair)) ss.
Proof.
  unfold label_level;rewrite row_pairs,map_map.
  set (rows:=input_rows ss pair); set (f:=field_width (map pair ss));set (key:=key_field f).
  change (Permutation (map (fun p:row*nat=>fst(fst p)) (label_rows (value key) (sorted_values key (2*f) rows) 0)) ss).
  rewrite <-map_map,labels_payload.
  eapply Permutation_trans;[apply Permutation_map,Permutation_sym,sorted_permutation|].
  unfold rows,input_rows;rewrite map_map,map_id;apply Permutation_refl.
Qed.

Lemma level_names ss pair s n : In (s,n) (label_level ss pair) ->
   n=radix_pair_rank (map pair ss) (pair s).
Proof.
  unfold label_level;rewrite row_pairs;set (xs:=map pair ss);set (f:=field_width xs);set (key:=key_field f).
  set (rows:=input_rows ss pair);set (sorted:=sorted_values key (2*f) rows).
  intro E;apply in_map_iff in E as [[r k] [R H]];destruct r as [t a];injection R as <- <-.
  pose proof (@in_map _ _ (@fst row nat) _ _ H) as Member;rewrite labels_payload in Member;cbn [fst] in Member.
  assert (Origin:In (t,a) rows) by (eapply Permutation_in;[apply Permutation_sym,sorted_permutation|exact Member]).
  unfold rows,input_rows in Origin;apply in_map_iff in Origin as [x [A X]];injection A as -> A;subst a.
  pose proof (@in_map _ _ (fun p:row*nat=>(value key (fst p),snd p)) _ _ H) as Group.
  rewrite labels_codes in Group;unfold sorted, key,f,xs,rows in Group;rewrite row_codes in Group.
  assert (Present: In (pair t) xs) by (unfold xs;apply in_map;exact X).
  pose proof (@rank_table_entry xs (pair t) Present) as G.
  apply (proj2 (@scan_groups_exact (ordered_codes xs) 0 _ _ k _ (codes_ordered xs) Group G));reflexivity.
Qed.

Lemma read_uniform rows s n : In s (map fst rows) ->
  (forall k,In (s,k) rows->k=n) -> read_name rows s=n.
Proof.
  induction rows as [|[t k] rows IH];cbn;[tauto|].
  intros M Same;destruct (site_equal s t) as [->|N];[apply Same;now left|].
  apply IH;[intuition congruence|intros;apply Same;now right].
Qed.
Lemma read_absent rows s : ~ In s (map fst rows) -> read_name rows s=0.
Proof.
  induction rows as [|[t k] rows IH];cbn;[reflexivity|].
  intros M;destruct (site_equal s t);[subst;tauto|];apply IH;tauto.
Qed.

Theorem label_level_exact ss pair s :
  read_name (label_level ss pair) s =
  read_name (map (fun t=>(t,radix_pair_rank (map pair ss) (pair t))) ss) s.
Proof.
  destruct (in_dec site_equal s ss) as [M|N].
  - rewrite read_mapped by exact M;apply read_uniform;[|intros;now apply level_names].
    eapply Permutation_in;[apply Permutation_sym,level_domains|exact M].
  - rewrite !read_absent;[reflexivity|rewrite map_map,map_id;exact N|].
    intro M;apply N;eapply Permutation_in;[apply level_domains|exact M].
Qed.

Section Bank.
Variables (bank:list nat) (padding:nat) (views:list view).
Fixpoint build_levels j : table :=
  match j with
  | 0 => build bank padding views radix_pair_rank 0
  | S k => let w:=2^k in let old:=build_levels k in
    label_level (sites bank views (2*w)) (successors bank views w old)
  end.

Theorem batched_names_exact j : forall s,read_name (build_levels j) s =
  read_name (build bank padding views radix_pair_rank j) s.
Proof.
  induction j as [|k IH];intro s;[reflexivity|].
  cbn [build_levels build];rewrite label_level_exact. set (w:=2^k).
  set (ss:=sites bank views (2*w)).
  assert (Eq:forall a,successors bank views w (build_levels k) a =
        successors bank views w (build bank padding views radix_pair_rank k) a).
  { intro;unfold successors,read;now rewrite !IH. }
  rewrite (map_ext _ _ Eq);f_equal;apply map_ext;intro t;now rewrite Eq.
Qed.
End Bank.
Print Assumptions label_level_exact.
Print Assumptions batched_names_exact.
