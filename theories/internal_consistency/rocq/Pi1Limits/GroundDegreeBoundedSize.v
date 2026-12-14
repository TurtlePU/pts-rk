(** Unshared size of the complete Good elimination at an arbitrary cutoff.
    A level pays a full list of at most n+2 alternatives. Nested elimination
    over two arguments consequently uses two list bounds. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRProofs.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationSize
 GroundDegreeBoundedRealizer GroundDegreeBoundedSizeLeaves GroundDegreeBoundedSizeBudget.
Import ListNotations Codes.
Unset Implicit Arguments.

Definition batch n k xs := forall t, In t xs -> paid n k t.
Lemma number n i k : i<=index_cap n -> paid n k (num i).
Proof. intro h;apply atom_paid;pose proof(numeral_bound _ _ h);unfold base;lia. Qed.
Lemma observation n i k : i<=index_cap n -> paid n k (obs i).
Proof. intro h;apply atom_paid;pose proof(observed_bound _ _ h);unfold base;lia. Qed.
Lemma order_atom n i j k : i<=index_cap n -> j<=index_cap n -> paid n k (ground_order i j).
Proof. intros h h';apply atom_paid;pose proof(order_bound _ _ _ h h').
 eapply Nat.le_trans;[eassumption|];eapply Nat.le_trans with (m:=sums(index_cap n));
 [unfold sums;apply Nat.mul_le_mono_r;lia|unfold base;lia]. Qed.
Lemma product_atom n i j k : i+j+i*j<=index_cap n ->
 paid n k (closed(Kernel.ground_mul_proof i j)).
Proof. intro h;apply atom_paid;eapply Nat.le_trans;[apply product_bound, h|].
 eapply Nat.le_trans with (m:=products(index_cap n));
 [unfold products;apply Nat.mul_le_mono_r;lia|unfold base;lia]. Qed.
Lemma sum_atom n i j k : i+j<=index_cap n ->
 paid n k (closed(Kernel.ground_add_proof i j)).
Proof. intro h;apply atom_paid;eapply Nat.le_trans;[apply sum_bound, h|].
 eapply Nat.le_trans with (m:=sums(index_cap n));
 [unfold sums;apply Nat.mul_le_mono_r;lia|unfold base;lia]. Qed.
Lemma constant n k t : In t library -> paid n k (closed t).
Proof. intros h;apply atom_paid;pose proof(stock_entry _ h);unfold base;lia. Qed.
Lemma motive n k : paid n k (closed(lam Domain (InvariantAt n V0))).
Proof. apply atom_paid;pose proof(raw_motive n);unfold base;lia. Qed.
Lemma challenge n k : paid n k (closed(no_back n)).
Proof. apply atom_paid;pose proof(raw_no_back n);unfold base;lia. Qed.
Lemma sort_atom n k i : paid n k (closed(𝓤 i)).
Proof. apply atom_paid,first. Qed.
Lemma list_fee n k l x : l<=n+2 -> x<=height n k ->
 x+l*S(height n k)<=height n (S k).
Proof. rewrite layer;pose proof (floor n k);pose proof(first n).
 assert(n<=base n) by (unfold base,numerals;pose proof(indices_fit n);nia).
 intros h h';eapply Nat.le_trans with (m:=x+(n+2)*S(height n k));[nia|nia]. Qed.
Lemma spine_paid n k xs f : length xs<=n+2 -> batch n k xs -> paid n k f ->
 paid n (S k)(spine xs f).
Proof. intros len xs' f';eapply Nat.le_trans;[apply(spine_limit _ _ _ xs')|now apply list_fee]. Qed.
Lemma neg_paid n k t : paid n k t -> paid n (S k)(negate t).
Proof. intro h;apply arrow_paid;[assumption|apply constant;let xs:=eval unfold library in library in select_entry Bottom xs]. Qed.
Lemma nth_paid n k xs i : batch n k xs -> paid n k (nth i xs bottom).
Proof. intro h;destruct(Nat.lt_ge_cases i(length xs));[apply h,nth_In;assumption|].
 rewrite nth_overflow by lia;apply constant;let xs:=eval unfold library in library in select_entry Bottom xs. Qed.
Lemma sized_atoms n k x : paid n k x -> batch n (S(S k))(small_atoms n x).
Proof. intros hx t [i [<- hi]]%in_map_iff. unfold indices in hi;apply in_seq in hi.
 apply call_paid;[apply call_paid;[apply constant;let xs:=eval unfold library in library in select_entry Equality xs|assumption]|apply number;pose proof(indices_fit n);lia]. Qed.
Lemma sized_choices n k x : paid n k x -> batch n (S(S k))(choices n x).
Proof. intros hx t [inside|[<-|[]]]%in_app_iff;[eapply sized_atoms;eassumption|].
 apply call_paid;[apply call_paid;[apply constant;let xs:=eval unfold library in library in select_entry Order xs|apply number,indices_fit]|].
 eapply raise_paid;[exact hx|lia]. Qed.
Lemma length_atoms n x:length(small_atoms n x)<=n+2.
Proof. unfold small_atoms,indices;rewrite length_map,length_seq;lia. Qed.
Lemma length_choices n x:length(choices n x)<=n+2.
Proof. unfold choices,small_atoms,indices;rewrite length_app,length_map,length_seq;cbn [length];lia. Qed.
Lemma flat_paid n k xs : length xs<=n+2 ->batch n k xs -> paid n (S(S k))(flat xs).
Proof.
 intros len ok. assert(h:forall ys,batch n k ys ->
 weight(flat ys)<=weight bottom+length ys*S(height n (S k))).
 { induction ys;intros sm;cbn [flat fold_right length];[lia|].
   specialize(IHys ltac:(intros t it;apply sm;now right)).
   pose proof(neg_paid n k a (sm a (or_introl eq_refl))).
   fold (flat ys);cbn [weight];unfold paid in *;lia. }
 eapply Nat.le_trans;[apply h,ok|];apply list_fee;[assumption|].
 apply constant;let xs:=eval unfold library in library in select_entry Bottom xs.
Qed.
Lemma handlers n k xs offset b : length xs<=n+2 -> batch n k xs -> paid n k b ->
 paid n (S(S k))(bind_choices offset xs b).
Proof. intros len ok start;unfold bind_choices.
 eapply Nat.le_trans;[apply(lams_limit _ _ _ _ (height n (S k)));intros;apply neg_paid,nth_paid,ok|].
 unfold indices;rewrite length_seq;apply list_fee;[assumption|eapply raise_paid;[exact start|lia]]. Qed.
Lemma case_list n k x proof branch h : batch n k (choices n x)->paid n k proof->
 (forall i,i<=S n->paid n k (branch i (name h)))-> paid n (S(S k))(cases n x proof branch h).
Proof. intros ok source inside;unfold cases;apply spine_paid.
 - unfold indices;rewrite length_map,length_seq;lia.
 - intros t [i [<- hi]]%in_map_iff;apply lambda_paid;[apply nth_paid,ok|].
   unfold indices in hi;apply in_seq in hi;apply inside;lia.
 - eapply raise_paid;[exact source|lia].
Qed.

Definition object_budget n k x := paid n k (term_of x) /\ paid n k (GroundDegreeBoundedRealizer.observed x).
Ltac indices_fit_by_arithmetic := unfold index_cap in *;nia.
Ltac pay_fields :=
 lazymatch goal with
 | |- paid _ _ (closed(numeral _))=>apply number;indices_fit_by_arithmetic
 | |- paid _ _ (closed(Kernel.observed_numeral _))=>apply observation;indices_fit_by_arithmetic
 | |- paid _ _ (closed(Kernel.ground_order_proof _ _))=>apply order_atom;indices_fit_by_arithmetic
 | |- paid _ _ (closed(Kernel.ground_mul_proof _ _))=>apply product_atom;indices_fit_by_arithmetic
 | |- paid _ _ (closed(Kernel.ground_add_proof _ _))=>apply sum_atom;indices_fit_by_arithmetic
 | |- paid _ _ (closed(lam Domain (InvariantAt _ _)))=>apply motive
 | |- paid _ _ (closed(no_back _))=>apply challenge
 | |- paid _ _ (closed(𝓤 _))=>apply sort_atom
 | |- paid _ _ (closed ?t)=>apply constant;let xs:=eval unfold library in library in select_entry t xs
 | |- paid _ _ (name _)=>apply name_paid
 | |- paid _ _ (call _ _)=>apply call_paid;pay_fields
 | |- paid _ _ (arrow _ _)=>apply arrow_paid;pay_fields
 | |- paid _ _ (lambda _ _ _)=>apply lambda_paid;pay_fields
 | |- paid ?n ?k ?t=>match goal with H:paid n ?j ?u|-_=>unify t u;exact(raise_paid n j k t H ltac:(lia)) end
 end.
Ltac fields_budget := cbv beta iota zeta delta [invoke spine fold_left List.app
 num obs fields GroundDegreeBoundedRealizer.observed term_of numerical threshold obj equality order seen refl
 ord_refl sym trans ord_trans transport_order ground_order unary binary congr];pay_fields.

Lemma output_budget n x j eqj k : object_budget n k x -> paid n k eqj ->
 j<=index_cap n ->paid n (16+k)(output n x j eqj).
Proof. intros [a b] eqj' idx;unfold output;destruct(j<=?n);fields_budget. Qed.
Lemma positive_budget n x i e k : object_budget n k x ->paid n k e->
 i<=S n->paid n (16+k)(positive n x i e).
Proof. intros [a b] ep idx;unfold positive;destruct(i<=?n);fields_budget. Qed.
Lemma binary_object n k mul x y : object_budget n k x->object_budget n k y->
 object_budget n (5+k)(binary mul x y).
Proof. intros [a b][c d];destruct mul;split;fields_budget. Qed.
Lemma finite_budget n mul x y i j ei ej:object_budget n 0 x ->object_budget n 0 y ->
 i<=S n->j<=S n->paid n 0 ei->paid n 0 ej->paid n 48(finite_pair n mul x y i j ei ej).
Proof.
 intros X Y I J E F;unfold finite_pair;apply(output_budget _ _ _ _ 32).
 - destruct(binary_object n 0 mul x y X Y);split;eapply raise_paid;[eassumption|lia|eassumption|lia].
 - destruct X,Y,mul;fields_budget.
 - destruct mul;indices_fit_by_arithmetic.
Qed.
Lemma mixed_budget n right x y h:object_budget n 0 x->object_budget n 0 y->paid n 0 h->
 paid n 48(mixed_zero n right x y h).
Proof. intros X Y H;unfold mixed_zero;apply(output_budget _ _ _ _ 32).
 - destruct(binary_object n 0 true x y X Y);split;eapply raise_paid;[eassumption|lia|eassumption|lia].
 - destruct X,Y,right;fields_budget.
 - lia.
Qed.
Lemma branch_budget n mul x y i j ei ej : object_budget n 0 x->object_budget n 0 y->
 i<=S n->j<=S n->paid n 0 ei->paid n 0 ej->paid n 48(binary_branch n mul x y i j ei ej).
Proof.
 intros X Y I J E F;unfold binary_branch.
 destruct((i<=?n)&&(j<=?n));[now apply finite_budget|].
 destruct(mul&&(i=?0));[now apply mixed_budget|]. destruct(mul&&(j=?0));[now apply mixed_budget|].
 pose proof(positive_budget n x i ei 0 X E I).
 pose proof(positive_budget n y j ej 0 Y F J).
 destruct(negb(i<=?n)),mul;destruct X,Y;fields_budget.
Qed.

Ltac list_length := first [apply length_choices|apply length_atoms].
Ltac list_bound := first [apply sized_choices;fields_budget|apply sized_atoms;fields_budget].
Ltac whole :=
 lazymatch goal with
 | |- paid _ _ (bind_choices _ _ _)=>apply handlers;[list_length|list_bound|whole]
 | |- paid _ _ (cases _ _ _ _ _)=>apply case_list;[list_bound|whole|intros;cbv beta;whole]
 | |- paid _ _ (flat _)=>apply flat_paid;[list_length|list_bound]
 | |- paid _ _ (output _ _ _ _)=>eapply raise_paid;
     [apply(output_budget _ _ _ _ 16);[split;fields_budget|fields_budget|indices_fit_by_arithmetic]|lia]
 | |- paid _ _ (binary_branch _ _ _ _ _ _ _ _)=>eapply raise_paid;
     [apply branch_budget;[split;fields_budget|split;fields_budget|assumption|assumption|fields_budget|fields_budget]|lia]
 | |- paid _ _ (lambda _ _ _)=>apply lambda_paid;whole
 | |- paid _ _ (arrow _ _)=>apply arrow_paid;whole
 | |- paid _ _ (call _ _)=>apply call_paid;whole
 | |- paid _ _ (invariant _ _)=>unfold invariant;whole
 | |- paid _ _ (spine _ _)=>cbn [spine fold_left];whole
 | |- paid _ _ (if ?b then _ else _)=>destruct b;whole
 | _=>fields_budget
 end.
Lemma initial_size n:paid n 72(initial n).
Proof. unfold initial,pack_inv;cbv beta iota zeta;whole. Qed.
Lemma step_size n:paid n 72(step n).
Proof. unfold step,receive_inv;cbv beta iota zeta;whole. Qed.
Lemma combine_size n b:paid n 72(combine n b).
Proof. destruct b;unfold combine,receive_inv;cbv beta iota zeta;whole. Qed.
Definition budget n := height n 96 * nodes Bottom.
Theorem bounded_size n : nodes(bounded_term n)<=budget n.
Proof.
 unfold bounded_term,budget,finish;eapply Nat.le_trans;[apply (compile_cost _ _ _ (nodes Bottom));[vm_compute;lia|intro;lia]|].
 apply Nat.mul_le_mono_r;match goal with |- weight ?t<=_=>change (paid n 96 t) end.
 unfold receive_inv;cbv beta iota zeta.
 assert(head:paid n 78(spine [closed(lam Domain(InvariantAt n V0));initial n;step n;combine n false;combine n true](name 1))).
 { cbn [spine fold_left].
   apply call_paid;[|exact(raise_paid n 72 77 _ (combine_size n true) ltac:(lia))].
   apply call_paid;[|exact(raise_paid n 72 76 _ (combine_size n false) ltac:(lia))].
   apply call_paid;[|exact(raise_paid n 72 75 _ (step_size n) ltac:(lia))].
   apply call_paid;[|exact(raise_paid n 72 74 _ (initial_size n) ltac:(lia))].
   apply call_paid;[apply name_paid|apply motive]. }
 remember (spine [closed(lam Domain(InvariantAt n V0));initial n;step n;combine n false;combine n true](name 1)) as fold in *.
 whole.
Qed.
Print Assumptions bounded_size.
