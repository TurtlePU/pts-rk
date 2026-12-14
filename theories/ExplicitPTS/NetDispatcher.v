From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMPatternRules PRAMPatternSelection NetProbeRollback RAMSourceContexts.
Import ListNotations.
(** The instruction lists, pattern and untried suffix are static sites in
    a fixed finite stock. The two lists of data roots are the site's ports.
    While rolling a failed attempt back, undo consumes the saved root or
    rebuilds the exact data constructor previously inspected. *)
Inductive state:=search(stock:list patch)(x:tree)|checking(p:patch)(later:list patch)(instructions seen:list probe)(todo saved:list tree)
 |retreat(later:list patch)(seen:list probe)(todo saved:list tree)|found(x:tree)|miss(x:tree).
Definition step s:=match s with search [] x=>miss x|search(p::ps)x=>checking p ps(probes(fst p))[] [x][]
 |checking p ps [] seen [] saved=>found(fill(wires(fst p))(rev saved)(snd p))|checking p ps [] seen ts saved=>retreat ps seen ts saved
 |checking p ps (i::more) seen ts saved=>match probe_step i ts saved with Some(t,v)=>checking p ps more(i::seen)t v|None=>retreat ps seen ts saved end
 |retreat ps [] [x] []=>search ps x|retreat ps(i::seen) ts saved=>match undo i ts saved with Some(t,v)=>retreat ps seen t v|None=>s end|_=>s end.
Inductive steps:state->nat->state->Prop:=idle s:steps s 0 s|next s t n:steps(step s)n t->steps s(S n)t.
Lemma link s i t:steps s i t->forall n u,steps t n u->steps s(i+n)u. Proof. induction 1;intros;cbn;auto using steps. Qed.
Lemma once s t:step s=t->steps s 1 t. Proof. intros <-;apply next,idle. Qed.
Definition outcome p ps seen ts saved (scan:option(list tree*list tree)):=match scan with Some([],values)=>found(fill(wires(fst p))(rev values)(snd p))|_=>retreat ps seen ts saved end.
Lemma run_attempt code:forall p ps seen ts saved,exists n,n<=2*length code+1 /\
 steps(checking p ps code seen ts saved)n(outcome p ps seen ts saved(walk ts saved code)).
Proof. induction code as [|i rest IH];intros p ps seen ts saved.
 - exists 1;split;[lia|];destruct ts;apply once;reflexivity.
 - cbn [walk];destruct(probe_step i ts saved)as [[u v]|]eqn:T.
   + destruct(IH p ps(i::seen)u v)as [n [N Go]];destruct(walk u v rest)as [[[|x tail] values]|]eqn:R;cbn [outcome] in Go |- *.
     * exists(S n);split;[cbn;lia|apply next;cbn [step];now rewrite T].
     * exists(S(n+1));split;[cbn;lia|apply next;cbn [step];rewrite T;eapply link;[exact Go|apply once;cbn [step];now rewrite(restores _ _ _ _ _ T)]].
     * exists(S(n+1));split;[cbn;lia|apply next;cbn [step];rewrite T;eapply link;[exact Go|apply once;cbn [step];now rewrite(restores _ _ _ _ _ T)]].
   + exists 1;split;[lia|apply once;cbn [step];now rewrite T]. Qed.
Fixpoint first stock x:=match stock with []=>None|p::ps=>match choose p x with Some y=>Some y|None=>first ps x end end.
Definition result x o:=match o with Some y=>found y|None=>miss x end.
Fixpoint fee (stock:list patch):=match stock with []=>1|p::ps=>2*length(probes(fst p))+3+fee ps end.
Lemma search_exact stock x:exists n,n<=fee stock /\steps(search stock x)n(result x(first stock x)).
Proof. induction stock as [|[l r] ps [m [M Remaining]]];[exists 1;split;[apply Nat.le_refl|apply once;reflexivity]|].
 destruct(run_attempt(probes l)(l,r)ps [] [x][])as [n [N Go]];cbn [fst snd] in Go;cbn [fee fst first choose];unfold choose;destruct(walk[x][] (probes l))as [[[|z tail] values]|]eqn:Scan;cbn [outcome fst snd result] in Go |- *.
 - exists(S n);split;[lia|apply next;exact Go].
 - exists(S(n+S m));split;[lia|apply next;eapply link;[exact Go|apply next;exact Remaining]].
 - exists(S(n+S m));split;[lia|apply next;eapply link;[exact Go|apply next;exact Remaining]]. Qed.
Lemma selection stock:Forall linear stock->orthogonal stock=true->forall p x y,In p stock->realizes p x y->first stock x=Some y.
Proof. induction 1 as [|q qs L LS IH];intros O p x y P R;[contradiction|]. cbn [first];destruct P as [<-|P];[now rewrite(choose_exact _ _ _ L R)|].
 destruct(choose q x)as [z|]eqn:M;[|apply IH with(p:=p);[exact(proj2(proj1(andb_true_iff _ _)O))|exact P|exact R]].
 destruct(choose_sound q x z L M)as [a [A _]];destruct R as [b [B Y]];assert(E:q=p)by(eapply unique_input with(stock:=q::qs)(a:=a)(b:=b);[exact O|now left|now right|congruence]);subst q;rewrite (choose_exact p x y L ltac:(exists b;auto)) in M;symmetry;exact M. Qed.
(** A single launch at a static root starts the next dispatch; the
    final program root is recognized by its public return tag. *)
Inductive calls (stock:list patch):tree->nat->tree->Prop:=already x:calls stock x 0 x
 |call x y z k n:steps(search stock x)k(found y)->calls stock y n z->calls stock x(k+n)z.
Theorem execute stock x n z:Forall linear stock->orthogonal stock=true->RAMSourceContexts.path stock x n z->exists k,k<=fee stock*n /\calls stock x k z.
Proof. intros L O H;induction H as [x|x z y n p P R Tail [j [J More]]];[exists 0;split;[lia|constructor]|].
 destruct(search_exact stock x)as [k [K Go]];rewrite(selection _ L O _ _ _ P R)in Go;exists(k+j);split;[rewrite Nat.mul_succ_r;lia|eapply call;eassumption]. Qed.
