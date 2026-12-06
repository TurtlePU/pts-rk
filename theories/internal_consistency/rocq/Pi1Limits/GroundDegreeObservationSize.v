(** Unshared tree size of the finite observer, including all type annotations
    and all the entries of all four-argument laws. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRFiniteLawElimination DirectRRelationTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeTableSize.
Import ListNotations Codes FiniteLawElimination RelationTables.
Unset Implicit Arguments.
Fixpoint weight t := match t with closed a=>nodes a |name _=>1
 |call f u|arrow f u|lambda _ f u=>S(weight f+weight u) end.
Lemma compile_cost t : forall n (env:nat->Term nat n) b,
 1<=b -> (forall j,nodes(env j)<=b) -> nodes(scoped env t)<=weight t*b.
Proof.
 induction t;intros;cbn [scoped weight nodes].
 - rewrite lift_size;nia.
 - specialize(H0 i);lia.
 - specialize(IHt1 _ _ _ H H0);specialize(IHt2 _ _ _ H H0);nia.
 - specialize(IHt1 _ _ _ H H0).
   specialize(IHt2 _ (fun j=>if j=?i then V0 else shift(env j)) _ H
      ltac:(intro j; cbn beta; destruct (j =? i); [exact H|rewrite shift_size;apply H0]));nia.
 - unfold Arrow;cbn [nodes];rewrite shift_size.
   specialize(IHt1 _ _ _ H H0);specialize(IHt2 _ _ _ H H0);nia.
Qed.
Definition base q := budget q + nodes J2 + nodes top_proof + 10.
Lemma fits_data q i : weight(data q i)<=base q.
Proof.
 unfold data;cbn [weight];unfold base. destruct(Nat.lt_ge_cases i(length(FiniteData.data_arguments q))).
 - pose proof(data_limits q _ (nth_In _ Bottom H));lia.
 - rewrite nth_overflow by lia;unfold budget;nia.
Qed.
Lemma fits_point q i : weight(at_point q i)<=base q.
Proof. unfold at_point,base,budget;cbn [weight];pose proof(point_limit q i);nia. Qed.
Lemma fits_carrier q : weight(carrier q)<=base q.
Proof. unfold carrier,base,budget;cbn [weight];rewrite carrier_limit;nia. Qed.
Lemma spine_limit xs f b : (forall x,In x xs ->weight x<=b) ->
 weight(spine xs f)<=weight f+length xs*S b.
Proof.
 revert f;induction xs;intros;cbn [spine fold_left length];[lia|].
 specialize(IHxs (call f a) ltac:(intros;apply H;now right)).
 pose proof(H a (or_introl eq_refl));cbn [weight] in IHxs;lia.
Qed.
Lemma lams_limit (xs:list nat) A ids t b : (forall i,In i xs->weight(A i)<=b) ->
 weight(fold_right(fun i z=>lambda(ids i)(A i) z)t xs)<=weight t+length xs*S b.
Proof.
 induction xs;cbn [fold_right weight length];intro ok;[lia|].
 specialize(IHxs ltac:(intros;apply ok;now right));pose proof(ok a (or_introl eq_refl));lia.
Qed.
Fixpoint factor p := match p with arg _|origin=>1 |next x=>2+factor x
 |plus x y|times x y=>3+factor x+factor y end.
Lemma polynomial_limit q p vs : (forall v,In v vs->weight v<=base q) ->
 weight(interpret q p vs)<=factor p*base q.
Proof.
 intro small;pose proof(fits_data q 1);pose proof(fits_data q 2);pose proof(fits_data q 3);pose proof(fits_data q 4);
 assert(unit:1<=base q) by (unfold base;lia).
 induction p;cbn [interpret factor spine fold_left weight] in *;try nia.
 destruct (Nat.lt_ge_cases i(length vs)) as [inside|outside];[specialize(small _ (nth_In _ bottom inside));lia|].
 rewrite nth_overflow by lia;unfold bottom,base,budget;cbn [weight];nia.
Qed.
Definition atom_factor a:=let '(x,y):=ends a in 6+factor x+factor y.
Lemma formula_limit q a vs (small:forall v,In v vs->weight v<=base q):
 weight(formula q a vs)<=atom_factor a * base q.
Proof.
 destruct a as [x y|x y];cbn [formula ends spine fold_left negate atom_factor weight];
 pose proof(polynomial_limit q x vs small);pose proof(polynomial_limit q y vs small);
 pose proof(fits_data q 6);pose proof(fits_data q 7);unfold bottom;cbn [weight];
 unfold base,budget in *;nia.
Qed.
Lemma law_shape H : In H laws -> arity H<=4 /\ length(hypotheses H)<=3 /\
 atom_factor(conclusion H)<=30 /\ Forall(fun a=>atom_factor a<=30)(hypotheses H).
Proof. cbn [laws In];intros k;repeat destruct k as [<-|k];try contradiction;
 cbn [arity hypotheses conclusion length atom_factor ends factor];repeat constructor. Qed.
Lemma body_limit q H vs (law:In H laws)(small:forall v,In v vs->weight v<=base q):
 weight(body q H vs)<=128*base q.
Proof.
 destruct(law_shape _ law) as [_ [len [c ps]]]. pose proof(formula_limit q (conclusion H) vs small) as initial.
 unfold body,arrows. 
 assert(aux:forall xs f,Forall(fun a=>atom_factor a<=30)xs ->
 weight(fold_right arrow f (map (fun a=>formula q a vs) xs))<=weight f+length xs*(1+30*base q)).
 { intros xs f hs;induction hs;cbn [fold_right map weight length];[lia|].
   pose proof(formula_limit q x vs small);nia. }
 specialize(aux _ (formula q (conclusion H) vs) ps);unfold base in *;nia.
Qed.
Definition leaf_budget := 30*(2+nodes Bottom+nodes Top+nodes top_proof).
Lemma leaf_limit c H vs : In H laws -> weight(point_leaf c H vs)<=leaf_budget.
Proof.
 intro law;destruct(law_shape _ law) as [_ [len _]]. unfold point_leaf;set (bs:=map _ _) in *.
 assert(bl:length bs<=3) by (unfold bs;rewrite length_map;assumption).
 destruct bs as [|b [|d [|e [|g extra]]]];try (cbn [length] in bl;lia);
 destruct(truth c (conclusion H) vs);
 repeat match goal with t:bool|-_=>destruct t end;vm_compute;lia.
Qed.
Definition split_fee q l k := (2*q+8)^l*k.
Lemma split_limit q todo prefix goal leaf k :
 256*base q+leaf_budget<=k ->
 (forall xs, (forall v,In v xs->weight v<=base q) ->weight(goal xs)<=128*base q) ->
 (forall ids,weight(leaf ids)<=k) ->
 weight(split q todo prefix goal leaf)<=split_fee q (length todo) k.
Proof.
 intros room target endcase;revert prefix. induction todo as [|i rest ih];intro prefix.
 - change (weight (leaf prefix) <= 1*k). rewrite Nat.mul_1_l. apply endcase.
 - cbn [split length]. set (args:=map (at_point q) prefix ++ [name 8] ++ map name rest).
   assert(go:weight(goal args)<=128*base q).
   { apply target;unfold args;intros v [a|[<-|a]]%in_app_iff;
     [apply in_map_iff in a as [j [<- _]];apply fits_point| |apply in_map_iff in a as [j [<- _]]];
     cbn [weight];unfold base;lia. }
   pose proof(fits_carrier q).
   pose proof(spine_limit (map (fun j=>lambda 9 (closed J2)(split q rest (prefix++[j]) goal leaf))(indices q))
     (call(name(4+i))(lambda 8(carrier q)(padded(goal args))))
     (1+nodes J2+split_fee q (length rest) k)
     ltac:(intros t [j [<- _]]%in_map_iff;cbn [weight];specialize(ih(prefix++[j]));lia)) as bill.
   unfold indices in bill;rewrite length_map,length_seq in bill.
   cbn [weight padded] in bill;cbn [weight unit2];unfold split_fee in *;cbn [Nat.pow].
   assert(1<=(2*q+8)^length rest) by (pose proof (Nat.pow_nonzero (2*q+8)(length rest) ltac:(lia));lia).
   (* Pay for one extra lambda per branch from the multiplier. *)
   unfold indices. set (u:=(2*q+8)^length rest*k) in *.
   assert(ku:k<=u) by (unfold u;nia).
   assert(jfee:2+nodes J2<=u) by (unfold base in room;lia).
   assert(head:weight(carrier q)+weight(goal args)+nodes J2+nodes Top+8 <= 8*u)
     by (unfold base,leaf_budget in room; unfold base in go,H;lia).
   pose proof(Nat.mul_le_mono_l _ _ q jfee).
   replace ((2*q+8)*(2*q+8)^length rest*k) with ((2*q+8)*u) by (unfold u;nia).
   nia.
Qed.

Definition allowance q := 256*base q+leaf_budget.
Definition enumeration q := split_fee q 4 (allowance q).
Lemma four q n : n<=4 -> split_fee q n (allowance q)<=enumeration q.
Proof. unfold enumeration,split_fee;intro hn;apply Nat.mul_le_mono_r,Nat.pow_le_mono_r;lia. Qed.
Lemma guards q n t : weight(guard_lams q n t)<=weight t+n*(4+2*base q).
Proof.
 unfold guard_lams,indices. generalize (seq 0 n) (length_seq n 0).
 intros xs <-. induction xs;cbn [length fold_right weight];[lia|].
 pose proof(fits_data q 5);pose proof(fits_carrier q);lia.
Qed.
Lemma horn_limit q H : In H laws -> weight(horn_term q H)<=enumeration q+4*(4+2*base q).
Proof. intro ok;destruct(law_shape _ ok) as [ar _];unfold horn_term.
 pose proof(split_limit q (indices(arity H)) [] (body q H) (point_leaf (pred q) H)
   (allowance q) (Nat.le_refl _) (fun vs=>body_limit q H vs ok)
   ltac:(intro ids;pose proof(leaf_limit (pred q) H ids ok);unfold allowance;lia)) as b.
 unfold indices in b;rewrite length_seq in b. pose proof(four q _ ar).
 eapply Nat.le_trans;[apply guards|unfold indices;nia].
Qed.
Definition law_budget q := enumeration q + (q+5)*(8+4*base q).
Lemma motive_branches q t :
 weight(fold_right (fun i b=>lambda (16+i)(call(name 14)(at_point q i)) b)t(indices q))
 <=weight t+q*(3+base q).
Proof.
 pose proof(lams_limit (indices q) (fun i=>call(name 14)(at_point q i))
 (fun i=>16+i) t (2+base q) ltac:(intros i _;cbn [weight];pose proof(fits_point q i);lia)) as b.
 unfold indices in *;rewrite length_seq in b;lia.
Qed.
Lemma admission_limit q n op : n<=2 -> factor op<=8 -> weight(admission q n op)<=law_budget q.
Proof.
 intros ar sz;unfold admission.
 pose proof(split_limit q (indices n) [] (fun vs=>call(name 14)(interpret q op vs))
   (fun vs=>name(16+value(pred q)op vs)) (allowance q) (Nat.le_refl _)
   ltac:(intros vs h;cbn [weight];pose proof(polynomial_limit q op vs h);unfold base in *;nia)
   ltac:(intro vs;cbn [weight];unfold allowance,base;lia)) as b.
 unfold indices in b;rewrite length_seq in b. pose proof(four q n ltac:(lia)).
 eapply Nat.le_trans;[apply guards|cbn [weight]].
 match goal with |-context[weight(fold_right _ ?t _)] =>pose proof(motive_branches q t) as bs end.
 unfold indices in *;pose proof(fits_carrier q);unfold law_budget;cbn [nodes];nia.
Qed.
Lemma observation_limit q t : In t(observation q)->weight t<=law_budget q.
Proof.
 unfold observation;rewrite !in_app_iff;intros [entry|[extra|horn]].
 - apply in_map_iff in entry as [x [<- member]];cbn [weight].
   pose proof(data_limits q x member);unfold law_budget,base;nia.
 - destruct extra as [<-|[<-|[<-|[<-|[]]]]];try (apply admission_limit;cbn [factor];lia).
   unfold choose_point;cbn [weight]. pose proof(motive_branches q (name(16+0))).
   cbn [weight] in H;pose proof(fits_carrier q);unfold law_budget;cbn [nodes];nia.
 - apply in_map_iff in horn as [H [<- ok]];pose proof(horn_limit q H ok);unfold law_budget;nia.
Qed.
Lemma challenge_size q T : nodes(challenge q(closed T))<=
 (nodes T+31*(1+law_budget q)+nodes top_proof+4)*nodes Bottom.
Proof.
 unfold challenge,finish. eapply Nat.le_trans;[apply compile_cost with (b:=nodes Bottom);
 [apply nodes_positive|intro;lia]|]. apply Nat.mul_le_mono_r. cbn [weight].
 pose proof(spine_limit (observation q)(name 15)(law_budget q)(observation_limit q)).
 change (length(observation q)) with 31 in H. cbn [weight] in H;lia.
Qed.
Lemma numeral_size n : nodes(numeral n)=nodes zero+n*(1+nodes successor).
Proof. induction n;cbn [numeral nodes];lia. Qed.
Theorem separation_size m n : nodes(neq m n)<=
 (nodes Equality+2+2*nodes zero+(m+n)*(1+nodes successor)+
  31*(1+law_budget(2+Nat.min m n))+nodes top_proof+4)*nodes Bottom.
Proof. unfold neq;eapply Nat.le_trans;[apply challenge_size|].
 unfold EqAt;cbn [nodes];rewrite lift_size,!numeral_size;nia.
Qed.
Print Assumptions separation_size.
