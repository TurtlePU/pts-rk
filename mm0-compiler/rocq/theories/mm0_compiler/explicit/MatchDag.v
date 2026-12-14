From Stdlib Require Import List PeanoNat Bool Lia.
From PTSrk.MM0Compiler.Explicit Require StockPlan ScopeMasks ReplayWork.
Import ListNotations.
Inductive pattern := actual (id:nat) | private_atom (sort:nat) | branch (head:nat) (sons:list nat).
Record graph := Graph { node:nat->pattern; op:nat->option (nat*list nat);
 atom:nat->option (nat*nat); reserved:nat->bool }.
Definition bank:=nat->option nat.
Record state := State { memo:bank; owners:bank }.
Definition empty:=State (fun _=>None) (fun _=>None).
Definition extends (a b:bank):=forall i v,a i=Some v->b i=Some v.
Definition grows a b:=extends (memo a) (memo b) /\ extends (owners a) (owners b).
Lemma trans a b c : grows a b->grows b c->grows a c.
Proof. unfold grows,extends;firstorder. Qed.
Lemma store_fresh (m:bank) p e : m p=None -> extends m (StockPlan.put m p e).
Proof. unfold extends,StockPlan.put;intros E i v V;destruct (Nat.eqb_spec i p);congruence. Qed.
Lemma stored (m:bank) p e : StockPlan.put m p e p=Some e.
Proof. unfold StockPlan.put;now rewrite Nat.eqb_refl. Qed.
Definition match_node g s p e : option (state*list (nat*nat)) :=
 match memo s p with Some old=>if old=?e then Some(s,[]) else None |None=>
 let t:=State (StockPlan.put (memo s) p e) (owners s) in match node g p with
 | actual a=>if a=?e then Some(t,[]) else None
 | private_atom z=>match atom g e with Some(k,n)=>if (k=?z) && negb(reserved g n) then
   match owners s n with None=>Some(State (memo t) (StockPlan.put (owners s) n p),[])|_=>None end
   else None|_=>None end
 | branch h xs=>match op g e with Some(f,ys)=>if (f=?h)&&(length xs=?length ys)
     then Some(t,rev_append (combine xs ys) []) else None|_=>None end
 end end.
Definition mapped s jobs:=forall p e,In (p,e) jobs->memo s p=Some e.
Definition local g s p e:=match node g p with
 | actual a=>a=e
 | private_atom z=>exists n,atom g e=Some(z,n) /\ reserved g n=false /\ owners s n=Some p
 | branch h xs=>exists ys,op g e=Some(h,ys) /\ Forall2 (fun i j=>memo s i=Some j) xs ys end.
Lemma combine_pairs s xs ys : length xs=length ys -> mapped s (combine xs ys) ->
 Forall2 (fun i j=>memo s i=Some j) xs ys.
Proof. revert ys;induction xs;intros [|y ys] L M;cbn in L;try discriminate;constructor.
 - apply M;now left.
 - apply IHxs;[lia|];intros p e K;apply M;now right. Qed.
Lemma one g s p e t jobs : match_node g s p e=Some(t,jobs) ->
 grows s t /\ memo t p=Some e /\
 (forall x u,memo s x=None->memo t x=Some u->x=p /\ u=e) /\
 (memo s p=None->forall f,grows t f->mapped f jobs->local g f p e).
Proof. unfold match_node;destruct (memo s p) as [v|] eqn:M.
 - destruct (Nat.eqb_spec v e);try discriminate;intros [= <- <-];unfold grows,extends;intuition congruence.
 - assert (old:extends (memo s) (StockPlan.put (memo s) p e)) by now apply store_fresh.
   assert (new:forall x u,memo s x=None->StockPlan.put (memo s) p e x=Some u->x=p /\ u=e).
   { unfold StockPlan.put;intros x u N;destruct (Nat.eqb_spec x p);intuition congruence. }
   destruct (node g p) as [a|z|h xs] eqn:P.
   + destruct (Nat.eqb_spec a e);try discriminate;intros [= <- <-].
     split;[split;[exact old|intros i v H;exact H]|];split;[apply stored|];split;[exact new|].
     intros;unfold local;now rewrite P.
   + destruct (atom g e) as [[k n]|] eqn:A;try discriminate.
     destruct (_ && _) eqn:B;try discriminate;apply andb_true_iff in B as [K R];apply Nat.eqb_eq in K;subst k.
     apply negb_true_iff in R;destruct (owners s n) eqn:O;try discriminate;intros [= <- <-].
     split;[split;[exact old|now apply store_fresh]|];split;[apply stored|];split;[exact new|].
     intros _ f [_ G] _;unfold local;rewrite P;exists n;repeat split;auto;apply G,stored.
   + destruct (op g e) as [[k ys]|] eqn:A;try discriminate.
     destruct (_ && _) eqn:B;try discriminate;apply andb_true_iff in B as [K L];apply Nat.eqb_eq in K,L;subst k.
     intros [= <- <-];split;[split;[exact old|intros i v H;exact H]|];split;[apply stored|];split;[exact new|].
     intros _ f _ J;unfold local;rewrite P;exists ys;split;auto;apply combine_pairs;auto.
     intros i j I;apply J;rewrite rev_append_rev,app_nil_r;exact (proj1 (in_rev _ _) I). Qed.
Fixpoint walk g fuel s jobs := match jobs with []=>Some s|(p,e)::rest=>match fuel with
 | 0=>None |S f=>match match_node g s p e with Some(t,kids)=>walk g f t (kids++rest)|_=>None end end end.
Theorem reachable g f s jobs v : walk g f s jobs=Some v ->
 grows s v /\ mapped v jobs /\ forall p e,memo s p=None->memo v p=Some e->local g v p e.
Proof.
 assert (empty_jobs:forall t:state,grows t t /\ mapped t [] /\ forall p e,memo t p=None->memo t p=Some e->local g t p e).
 { intro t;split;[unfold grows,extends;auto|];split;[intros i j []|intros;congruence]. }
 revert s jobs;induction f;intros s [|[p e] rest] H;cbn [walk] in H;
 try (inversion H;subst;apply empty_jobs);try discriminate.
 - destruct (match_node g s p e) as [[t kids]|] eqn:E;try discriminate.
   destruct (one _ _ _ _ _ _ E) as [G [V [N C]]];destruct (IHf _ _ H) as [F [J A]].
   split;[eapply trans;eauto|];split.
   + intros i j [Eq|I];[inversion Eq;subst;apply (proj1 F);exact V|apply J,in_or_app;auto].
   + intros i j M Y;destruct (memo t i) as [x|] eqn:W;[|apply A;auto].
     pose proof ((proj1 F) _ _ W);assert (x=j) by congruence;subst x.
     destruct (N _ _ M W) as [-> ->];apply C;auto;intros i j I;apply J,in_or_app;auto. Qed.
Theorem matched g fuel p e v : walk g fuel empty [(p,e)]=Some v ->
 memo v p=Some e /\ (forall i j,memo v i=Some j->local g v i j).
Proof. intro W;destruct (reachable _ _ _ _ _ W) as [_ [M L]];split;[apply M;now left|];intros;apply L;auto. Qed.

(** The ghost owner table records which source dummy claimed a bit.
    Reserving a mask bit in the runtime implements exactly the same lookup. *)
Definition bits (owners:bank) mask:=forall n,ScopeMasks.bit mask n=true <-> exists p,owners n=Some p.
Lemma claim_bit owners mask k p : bits owners mask ->
 bits (StockPlan.put owners k p) (BinNat.N.lor mask (ScopeMasks.singleton k)).
Proof. intros M n;rewrite ScopeMasks.member_union,ScopeMasks.member_single,orb_true_iff.
 unfold StockPlan.put;destruct (Nat.eqb_spec n k) as [->|D].
 - rewrite Nat.eqb_refl;split;[intros _;exists p;reflexivity|intros _;right;reflexivity].
 - assert (R:(k=?n)=false) by (apply Nat.eqb_neq;congruence);rewrite R;rewrite (M n);intuition congruence. Qed.
Theorem dummy_injective g fuel p e v i j x y s t n :
 walk g fuel empty [(p,e)]=Some v -> node g i=private_atom s -> node g j=private_atom t ->
 memo v i=Some x->memo v j=Some y->atom g x=Some(s,n)->atom g y=Some(t,n)->i=j.
Proof. intros W I J X Y E F;destruct (matched _ _ _ _ _ W) as [_ A].
 pose proof (A _ _ X) as U;pose proof (A _ _ Y) as V;unfold local in U,V;rewrite I in U;rewrite J in V.
 destruct U as [l [L [_ O]]],V as [r [R [_ Q]]];inversion L;subst;congruence. Qed.
Print Assumptions matched.
Print Assumptions claim_bit.
Print Assumptions dummy_injective.

Definition fan g p:=match node g p with branch _ xs=>length xs|_=>0 end.
Fixpoint unpaid ids g s := match ids with []=>0 | p::ids=>
 (match memo s p with Some _=>0 | None=>fan g p end)+unpaid ids g s end.
Lemma fewer ids g s t : grows s t -> unpaid ids g t<=unpaid ids g s.
Proof. intros [M O];induction ids as [|p ids IH];[reflexivity|];cbn [unpaid].
 destruct (memo s p) eqn:S;[rewrite (M _ _ S)|destruct (memo t p)];lia. Qed.
Lemma paid ids g s t p e : grows s t -> In p ids -> memo s p=None -> memo t p=Some e ->
 unpaid ids g t+fan g p<=unpaid ids g s.
Proof. intros G I S T;induction ids as [|i ids IH];[contradiction|].
 cbn [unpaid];destruct (Nat.eq_dec i p) as [->|N].
 - rewrite S,T;pose proof (fewer ids g _ _ G);lia.
 - destruct I as [E|I];[congruence|specialize (IH I)].
   destruct (memo s i) eqn:M;[rewrite (proj1 G _ _ M)|destruct (memo t i)];lia. Qed.
Definition coherent s:=forall n p,owners s n=Some p->exists e,memo s p=Some e.
Lemma put_before (m f:bank) p e : extends m f -> f p=Some e -> extends (StockPlan.put m p e) f.
Proof. unfold StockPlan.put,extends;intros M F i j;destruct (Nat.eqb_spec i p) as [->|N];[intros [= <-];exact F|apply M]. Qed.
Lemma paired f xs ys : Forall2 (fun p e=>memo f p=Some e) xs ys ->
 length xs=length ys /\ mapped f (rev_append (combine xs ys) []).
Proof. intro H;rewrite rev_append_rev,app_nil_r;split.
 - induction H;cbn;congruence.
 - intros i j I;apply (proj2 (in_rev _ _)) in I;induction H;[contradiction|].
   destruct I as [E|I];[inversion E;subst;assumption|auto]. Qed.
Lemma ready g s f p e : grows s f -> coherent s -> memo f p=Some e -> local g f p e ->
 exists t jobs,match_node g s p e=Some(t,jobs) /\ grows t f /\ coherent t /\ mapped f jobs /\
 length jobs=(match memo s p with None=>fan g p|Some _=>0 end).
Proof. intros [M O] C E L;unfold match_node;destruct (memo s p) as [old|] eqn:K.
 - assert (old=e) by (pose proof (M _ _ K);congruence);subst;rewrite Nat.eqb_refl.
   exists s,[];split;[reflexivity|];split;[now split|];split;auto;split;[intros i j []|reflexivity].
 - pose proof (put_before _ _ _ _ M E) as F;pose proof (store_fresh _ _ e K) as U.
   assert (keep:coherent (State (StockPlan.put (memo s) p e) (owners s))).
   { intros n i I;destruct (C _ _ I) as [j J];exists j;apply U,J. }
   unfold local in L;unfold fan;destruct (node g p) as [a|z|h xs].
   + subst a;rewrite Nat.eqb_refl;eexists _,[];split;[reflexivity|];split;[split;assumption|];split;auto;split;[intros i j []|reflexivity].
   + destruct L as [n [A [R Q]]];rewrite A,Nat.eqb_refl,R;cbn [negb andb].
     destruct (owners s n) as [i|] eqn:I.
     * destruct (C _ _ I) as [v V];assert (p=i) by (pose proof (O _ _ I);congruence);congruence.
     * eexists _,[];split;[reflexivity|];split;[split;[exact F|now apply put_before]|];split.
       -- intros b k H;cbn in H;unfold StockPlan.put in H;destruct (Nat.eqb_spec b n);subst.
          ++ inversion H;subst;exists e;apply stored.
          ++ destruct (C _ _ H) as [v V];exists v;apply U,V.
       -- split;[intros i j []|reflexivity].
   + destruct L as [ys [A P]];destruct (paired _ _ _ P) as [N J].
     rewrite A,Nat.eqb_refl,N,Nat.eqb_refl;cbn [andb].
     eexists _,_;split;[reflexivity|];split;[split;assumption|];split;[exact keep|];split;[exact J|].
     rewrite rev_append_rev,app_nil_r,length_rev,length_combine,N,Nat.min_id;reflexivity.
Qed.
Theorem sufficient g ids f best s jobs :
 (forall p e,memo best p=Some e->In p ids /\ local g best p e) ->
 grows s best -> coherent s -> mapped best jobs -> length jobs+unpaid ids g s<=f ->
 exists out,walk g f s jobs=Some out.
Proof. intro valid;revert s jobs;induction f;intros s [|[p e] rest] G C J B;
 try (eexists;reflexivity).
 - cbn [length] in B;lia.
 - assert (V:memo best p=Some e) by (apply J;now left).
   destruct (valid _ _ V) as [I L];destruct (ready _ _ _ _ _ G C V L) as [t [kids [E [G' [C' [K Count]]]]]].
   destruct (one _ _ _ _ _ _ E) as [Grow [T _]].
   assert (B':length (kids++rest)+unpaid ids g t<=f).
   { rewrite length_app,Count;cbn [length] in B;destruct (memo s p) eqn:S.
     - pose proof (fewer ids g _ _ Grow);lia.
     - pose proof (paid ids g _ _ _ _ Grow I S T);lia. }
   destruct (IHf t (kids++rest) G' C') as [out H].
   + intros i j P;apply in_app_iff in P as [P|P];[now apply K|apply J;now right].
   + exact B'.
   + exists out;cbn [walk];now rewrite E. Qed.
Theorem complete g ids p e best :
 mapped best [(p,e)] -> (forall i j,memo best i=Some j->In i ids /\ local g best i j) ->
 exists out,walk g (1+unpaid ids g empty) empty [(p,e)]=Some out.
Proof. intros R V;eapply sufficient;[exact V|unfold grows,extends;split;discriminate|intros n k H;discriminate|exact R|reflexivity]. Qed.
Print Assumptions complete.

Definition edges g p:=match node g p with branch _ xs=>xs|_=>[] end.
Lemma charged ids g : unpaid ids g empty=ReplayWork.slots (map (fun i=>(i,edges g i)) ids).
Proof. induction ids as [|i ids IH];[reflexivity|];cbn [unpaid empty memo map ReplayWork.slots];
 rewrite <-IH;unfold fan,edges;destruct (node g i);reflexivity. Qed.

(** Interpret the matched pattern in any constructor algebra. The height is a
    proof parameter; the runtime compares IDs and never evaluates this fold. *)
Section Interpretation.
Context {X:Type} (g:graph) (v:state) (value:nat->X) (apply_:nat->list X->X) (name:nat->nat->X).
Hypotheses (branch_value:forall e h ys,op g e=Some(h,ys)->value e=apply_ h (map value ys))
           (atom_value:forall e z n,atom g e=Some(z,n)->value e=name z n).
Fixpoint sequence (xs:list (option X)):=match xs with []=>Some []|Some x::xs=>option_map (cons x) (sequence xs)|_=>None end.
Fixpoint eval fuel p:=match fuel with 0=>None |S f=>match node g p with
 | actual a=>Some(value a)
 | private_atom z=>match memo v p with Some e=>match atom g e with Some(_,n)=>Some(name z n)|_=>None end|_=>None end
 | branch h xs=>option_map (apply_ h) (sequence (map (eval f) xs)) end end.
Lemma seq_values (f:nat->option X) xs ys : Forall2 (fun p e=>f p=Some(value e)) xs ys ->
 sequence (map f xs)=Some(map value ys).
Proof. induction 1;[reflexivity|];cbn [map];rewrite H;cbn [sequence];now rewrite IHForall2. Qed.
Theorem interpretation (height:nat->nat)
 (ordered:forall p h xs j,node g p=branch h xs->In j xs->height j<height p)
 (correct:forall i j,memo v i=Some j->local g v i j) :
 forall fuel p e,height p<fuel -> memo v p=Some e -> eval fuel p=Some(value e).
Proof. induction fuel;intros p e D M;[lia|];pose proof (correct _ _ M) as C.
 cbn [eval];unfold local in C;destruct (node g p) as [a|z|h xs] eqn:E.
 - now rewrite C.
 - destruct C as [n [A _]];rewrite M,A;now rewrite (atom_value _ _ _ A).
 - destruct C as [ys [Y K]];assert (T:Forall2 (fun i j=>eval fuel i=Some(value j)) xs ys).
   { assert (small:forall j,In j xs->height j<fuel) by (intros;specialize (ordered _ _ _ _ E H);lia).
     clear E Y ordered;revert small;induction K;intro Small;constructor.
     - apply IHfuel;[apply Small;now left|exact H].
     - apply IHK;intros i I;apply Small;now right. }
   rewrite (seq_values _ _ _ T);cbn;now rewrite (branch_value _ _ _ Y). Qed.
End Interpretation.
Print Assumptions interpretation.
