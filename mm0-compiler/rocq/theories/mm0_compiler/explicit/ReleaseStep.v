From Stdlib Require Import List PeanoNat Bool Lia.
From PTSrk.MM0Compiler.Explicit Require Mixed MMBRead.
Import ListNotations.
Import Mixed.

(** Expression construction, lookup, sorting and matching are shared arena
    operations. The dispatcher takes their actual returned data. No witness
    for a stack transition is an input to this evaluator. *)
Record arena := Arena {
  arity:nat->nat; parameters:nat->nat; premises:nat->nat;
  make:nat->list nat->option nat; new_atom:nat->nat->option nat;
  instantiate:nat->list nat->option (list nat*nat);
  sorted:nat->nat->bool; parts:nat->nat->option (list pair); expands:nat->nat->bool }.
Definition operations_of d := Ops
  (fun f args e=>length args=arity d f /\ make d f args=Some e)
  (fun z k e=>new_atom d z k=Some e)
  (fun i args hs goal=>length args=parameters d i /\ length hs=premises d i /\ instantiate d i args=Some(hs,goal))
  (fun a b=>sorted d a b=true) (parts d) (expands d).
Definition expression x := match x with expr e=>Some e|_=>None end.
Definition derivation x := match x with proof e p=>Some(e,p)|_=>None end.
Fixpoint take {A} (get:cell->option A) n s : option (list A*list cell) :=
  match n,s with 0,_=>Some([],s)|S k,x::xs=>
    match get x,take get k xs with Some a,Some(t,r)=>Some(a::t,r)|_,_=>None end|_,_=>None end.
Lemma take_exact {A} (get:cell->option A) put
 (inverse:forall x a,get x=Some a <-> x=put a) n s xs rest :
 take get n s=Some(xs,rest) <-> length xs=n /\ s=map put xs++rest.
Proof. revert s xs rest;induction n;intros s xs rest;cbn [take].
 - split;[intros [= <- <-];auto|intros [L E];destruct xs;cbn in *;congruence].
 - destruct s as [|x s];[split;[discriminate|intros [L E];destruct xs;cbn in *;discriminate]|].
   split.
   + destruct (get x) as [v|] eqn:V,(take get n s) as [[q r]|] eqn:R;try discriminate.
     intros [= <- <-];apply IHn in R as [L ->];apply inverse in V;subst;cbn;auto.
   + intros [L E];destruct xs as [|v xs];[discriminate|];inversion E;subst x s.
     rewrite (proj2 (inverse _ _) eq_refl),(proj2 (IHn _ xs rest));[reflexivity|cbn in L;split;congruence].
Qed.
Definition take_args := take expression.
Definition take_proofs := take derivation.
Lemma get_argument x a : expression x=Some a <-> x=expr a.
Proof. destruct x;cbn;split;congruence. Qed.
Lemma get_proof x p : derivation x=Some p <-> x=value p.
Proof. destruct p as [a w];destruct x;cbn [derivation value fst snd];split;intro E;inversion E;reflexivity. Qed.
Definition same (a b:list nat) := if list_eq_dec Nat.eq_dec a b then true else false.
Lemma same_eq xs ys : same xs ys=true <-> Forall2 eq xs ys.
Proof. unfold same;destruct (list_eq_dec _ xs ys) as [->|D].
 - split;[intros _;induction ys;constructor;auto|reflexivity].
 - split;[discriminate|intro H;apply Mixed.same_list in H;contradiction].
Qed.
Definition exec (d:arena) hs s h k c : option (event*state) :=
 match c with
 | term keep f=>match take_args (arity d f) s with Some(xs,r)=>
    match make d f (rev xs) with Some e=>Some(idle,(expr e::r,stash keep (expr e) h,k))|_=>None end|_=>None end
 | dummy z=>option_map (fun e=>(idle,(expr e::s,h++[expr e],k))) (new_atom d z (length h))
 | ref i=>match nth_error h i with
   | Some(expr a)=>Some(idle,(expr a::s,h,k))|Some(proof a p)=>Some(push_proof,(proof a p::s,h,k))
   | Some(ticket a b)=>match s with owed x y::r=>if (a=?x)&&(b=?y) then Some(idle,(r,h,k)) else None|_=>None end|_=>None end
 | hyp=>match s,nth_error hs k with expr a::r,Some b=>if a=?b then
   Some(assumption a b,(r,h++[proof a (premise k)],S k)) else None|_,_=>None end
 | invoke keep i=>match s with expr a::s'=>match take_args (parameters d i) s' with Some(xs,s'')=>
   match take_proofs (premises d i) s'',instantiate d i (rev xs) with Some(vs,r),Some(w,b)=>
   let ps:=rev vs in if (a=?b)&&same (map fst ps) w then
   let p:=proof a (apply_rule i (rev xs) (map snd ps)) in Some(call (map fst ps) w a b,(p::r,stash keep p h,k))
   else None|_,_=>None end|_=>None end|_=>None end
 | cast=>match s with proof b p::expr a::r=>if sorted d a b then
   Some(transport b a,(owed a b::proof a p::r,h,k)) else None|_=>None end
 | refl=>match s with owed a b::r=>if a=?b then Some(idle,(r,h,k)) else None|_=>None end
 | sym=>match s with owed a b::r=>Some(idle,(owed b a::r,h,k))|_=>None end
 | cong=>match s with owed a b::r=>option_map (fun ps=>(idle,(map port ps++r,h,k))) (parts d a b)|_=>None end
 | unfold_=>match s with expr m::owed a b::r=>if expands d a m then Some(idle,(owed m b::r,h,k)) else None|_=>None end
 | cut=>match s with owed a b::r=>Some(idle,(owed a b::ticket a b::r,h,k))|_=>None end
 | store=>match s with ticket a b::r=>Some(idle,(r,h++[ticket a b],k))|_=>None end
 | save=>match s with []|owed _ _::_=>None|x::_=>Some(idle,(s,h++[x],k)) end end.
Definition dispatch d hs (x:state) c := let '(s,h,k):=x in exec d hs s h k c.
Lemma take_rev {A} (get:cell->option A) put (H:forall x a,get x=Some a <-> x=put a) xs rest :
  take get (length xs) (map put (rev xs)++rest)=Some(rev xs,rest).
Proof. apply take_exact with (put:=put);auto using length_rev. Qed.
Theorem complete d hs x c e y : step (operations_of d) hs eq x c e y -> dispatch d hs x c=Some(e,y).
Proof. induction 1;cbn [dispatch exec operations_of construct allocate application same_sort children matches] in *.
 - destruct H as [<- H];unfold take_args;rewrite (take_rev _ _ get_argument),rev_involutive,H;reflexivity.
 - now rewrite H.
 - now rewrite H.
 - now rewrite H.
 - now rewrite H,!Nat.eqb_refl.
 - now rewrite H,H0,Nat.eqb_refl.
 - destruct H as [<- [<- H]];apply Mixed.same_list in H0;subst b expected.
   unfold take_args,take_proofs;rewrite (take_rev _ _ get_argument),length_map,(take_rev _ _ get_proof),!rev_involutive,H,Nat.eqb_refl.
   unfold same;destruct (list_eq_dec _ _ _);cbn;try reflexivity;try congruence.
 - now rewrite H.
 - now rewrite Nat.eqb_refl.
 - reflexivity.
 - now rewrite H.
 - now rewrite H.
 - reflexivity.
 - reflexivity.
 - destruct x;try reflexivity;exfalso;eapply H;reflexivity.
Qed.
Lemma term_step d hs s h k keep f args r e : take_args (arity d f) s=Some(args,r) ->
  make d f (rev args)=Some e ->
  step (operations_of d) hs eq (s,h,k) (term keep f) idle
    (expr e::r,stash keep (expr e) h,k).
Proof. intro T;apply (take_exact _ _ get_argument) in T as [L ->];intro E.
  replace args with (rev (rev args)) at 1 by apply rev_involutive.
  apply build;split;auto;now rewrite length_rev. Qed.
Lemma call_step d hs k h s s' rest i keep a b args vs expected :
  take_args (parameters d i) s=Some(args,s') ->
  take_proofs (premises d i) s'=Some(vs,rest) ->
  instantiate d i (rev args)=Some(expected,b) ->
  a=b -> same (map fst (rev vs)) expected=true ->
  let p:=proof a (apply_rule i (rev args) (map snd (rev vs))) in
  step (operations_of d) hs eq (expr a::s,h,k) (invoke keep i)
       (call (map fst (rev vs)) expected a b) (p::rest,stash keep p h,k).
Proof. intros A P I E M;apply (take_exact _ _ get_argument) in A as [L ->].
  apply (take_exact _ _ get_proof) in P as [K ->];apply same_eq in M.
  assert (Op:application (operations_of d) i (rev args) expected b).
  { split;[now rewrite length_rev|];split;auto;apply Mixed.same_list in M;subst;now rewrite length_map,length_rev. }
  pose proof (theorem (operations_of d) hs eq rest h k keep i (rev args) (rev vs) expected a b Op M E) as T.
  now rewrite !rev_involutive in T.
Qed.
Theorem sound d hs x c e y : dispatch d hs x c=Some(e,y) -> step (operations_of d) hs eq x c e y.
Proof.
 destruct x as [[s h] k];destruct c;cbn [dispatch exec].
 - destruct (take_args _ _) as [[args r]|] eqn:A;try discriminate.
   destruct (make _ _ _) eqn:M;intros H;inversion H;subst;eapply term_step;eauto.
 - destruct (new_atom _ _ _) eqn:M;intros H;inversion H;subst;apply fresh;exact M.
 - destruct (nth_error h index) as [[a|a p|a b|a b]|] eqn:L;try discriminate.
   + intros [= <- <-];apply ref_expr,L.
   + intros [= <- <-];apply ref_proof,L.
   + destruct s as [|[| |x z|] r];try discriminate;destruct (_ && _) eqn:E;try discriminate.
     apply andb_true_iff in E as [A B];apply Nat.eqb_eq in A,B;subst;intros [= <- <-];apply ref_ticket,L.
 - destruct s as [|[a| | |] r];try discriminate;destruct (nth_error hs k) eqn:L;try discriminate.
   destruct (Nat.eqb_spec a n);intros H;inversion H;subst;eapply hypothesis;eauto.
 - destruct s as [|[a| | |] s];try discriminate.
   destruct (take_args _ _) as [[args r]|] eqn:A;try discriminate.
   destruct (take_proofs _ _) as [[ps tail]|] eqn:P;try discriminate.
   destruct (instantiate _ _ _) as [[w b]|] eqn:I;try discriminate.
   destruct (_ && _) eqn:E;try discriminate. apply andb_true_iff in E as [Eq S'];apply Nat.eqb_eq in Eq.
   intros [= <- <-];eapply call_step;eauto.
 - destruct s as [|[|b p| |] [|[a| | |] r]];try discriminate.
   destruct (sorted d a b) eqn:G;intros H;inversion H;subst;apply conversion;exact G.
 - destruct s as [|[| |a b|] r];try discriminate;destruct (Nat.eqb_spec a b);
     intros H;inversion H;subst;apply reflexive.
 - destruct s as [|[| |a b|] r];try discriminate;intros [= <- <-];apply symmetric.
 - destruct s as [|[| |a b|] r];try discriminate;destruct (parts d a b) eqn:P;
     intros H;inversion H;subst;apply congruent;exact P.
 - destruct s as [|[m| | |] [|[| |a b|] r]];try discriminate;destruct (expands d a m) eqn:E;
     intros H;inversion H;subst;apply unfolding;exact E.
 - destruct s as [|[| |a b|] r];try discriminate;intros [= <- <-];apply cutting.
 - destruct s as [|[| | |a b] r];try discriminate;intros [= <- <-];apply storing.
 - destruct s as [|[| | |] r];try discriminate;intros [= <- <-];apply keeping;discriminate.
Qed.
Fixpoint replay d hs x cs : option (list (command*event)*state) := match cs with []=>Some([],x)
| c::r=>match dispatch d hs x c with None=>None|Some(e,y)=>
    option_map (fun '(es,z)=>((c,e)::es,z)) (replay d hs y r) end end.
Theorem replay_exact d hs x cs es y : replay d hs x cs=Some(es,y) <->
  map fst es=cs /\ run (operations_of d) hs eq x es y.
Proof.
 split.
 - revert x es y;induction cs;intros x es y;cbn [replay].
   + intros [= <- <-];split;constructor.
   + destruct (dispatch d hs x a) as [[e t]|] eqn:D;try discriminate.
     destruct (replay d hs t cs) as [[out z]|] eqn:R;intros [= <- <-].
     destruct (IHcs _ _ _ R) as [L K];split;[cbn;congruence|econstructor;[apply sound,D|exact K]].
 - intros [<- R];induction R;cbn [map fst replay];[reflexivity|now rewrite (complete _ _ _ _ _ _ H),IHR].
Qed.
Fixpoint consume d hs x tape acc := match tape with
| []=>Some(rev_append acc [],x)
| w::ws=>match MMBRead.instruction w with None=>None|Some c=>
  match dispatch d hs x c with None=>None |Some(e,y)=>consume d hs y ws ((c,e)::acc) end end end.
Lemma consume_spec d hs tape x acc : consume d hs x tape acc =
  match MMBRead.instructions tape with None=>None|Some cs=>
    option_map (fun '(events,y)=>(rev_append acc events,y)) (replay d hs x cs) end.
Proof. revert x acc;induction tape as [|w ws IH];intros;[reflexivity|].
 cbn [consume MMBRead.instructions];destruct (MMBRead.instruction w) as [c|];[|reflexivity].
 destruct (dispatch d hs x c) as [[e y]|] eqn:E.
 - rewrite IH;destruct (MMBRead.instructions ws) as [cs|];[|reflexivity].
   cbn [replay];rewrite E;destruct (replay d hs y cs) as [[events z]|];[|reflexivity].
   reflexivity.
 - destruct (MMBRead.instructions ws);[cbn [replay];now rewrite E|reflexivity].
Qed.
Definition physical d hs initial tape:=consume d hs initial tape [].
Theorem physical_exact d hs initial tape es final : physical d hs initial tape=Some(es,final) <->
  map (fun p:command*event=>Release.word (fst p)) es=MMBRead.tokens tape /\
  run (operations_of d) hs eq initial es final.
Proof. unfold physical;rewrite consume_spec,<-map_map;split.
 - destruct (MMBRead.instructions tape) eqn:C;[|discriminate].
   destruct (replay d hs initial l) as [[out z]|] eqn:R;intros [= <- <-];apply replay_exact in R as [E R].
   rewrite E;split;auto;now apply MMBRead.program_decodes.
 - intros [C R];rewrite (proj2 (MMBRead.program_decodes _ _) C),
   (proj2 (replay_exact _ _ _ _ _ _) (conj eq_refl R));reflexivity.
Qed.
Print Assumptions physical_exact.

(** Seal a declaration only at the named conclusion, with exactly one proof
    on the stack, the declared number of hypotheses and no open equality. *)
Definition seal d c initial tape rep :=
 match physical d (ReleaseMeaning.hypotheses c) ([],map expr initial,0) tape with
 | Some(es,([proof a w],h,k))=>
   if (a=?ReleaseMeaning.conclusion c)&&(k=?length (ReleaseMeaning.hypotheses c))
   then Some (Release.Body initial (operations_of d) es h a w rep) else None
 | _=>None end.
Theorem sealed d c initial tape rep p site ls :
 ReleaseMeaning.semantics ls c (operations_of d) site ->
 seal d c initial tape rep=Some p ->
 Release.finished eq site ls c p /\ map (fun op:command*event=>Release.word (fst op)) (Release.commands p)=MMBRead.tokens tape.
Proof. intros S;unfold seal.
 destruct (physical d _ _ tape) as [[es [[s h] k]]|] eqn:R;try discriminate.
 destruct s as [|[|a w| |] [|x r]];try discriminate.
 destruct (_ && _) eqn:E;try discriminate;intros [= <-].
 apply andb_true_iff in E as [A K];apply Nat.eqb_eq in A,K.
 apply physical_exact in R as [W R];subst k;split;[exact (conj S (conj R A))|exact W].
Qed.
Print Assumptions sealed.
