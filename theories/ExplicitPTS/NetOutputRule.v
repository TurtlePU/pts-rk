From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetNativeRules NetProbeRules NetProbeRollback PRAMPatternRules PRAMPatternSelection.
Import ListNotations.
Definition image (p:patch):=let ks:=wires(fst p) in fill ks(rev(links 0(length ks)))(snd p).
Lemma grabbed env key keys vs:plug env(grab key keys vs)=grab key keys(map(plug env)vs).
Proof. revert vs;induction keys as [|i ks IH];intros [|v ls];cbn [grab plug map];try reflexivity;destruct(key=?i);auto. Qed.
Lemma natural p env ks vals:plug env(fill ks vals p)=fill ks(map(plug env)vals)p.
Proof. induction p;cbn [plug fill];auto using grabbed;congruence. Qed.
Lemma emit p saved:length saved=length(wires(fst p))->plug saved(image p)=fill(wires(fst p))(rev saved)(snd p).
Proof. intro L;unfold image;rewrite natural,map_rev,<-L;assert(R:map(plug saved)(links 0(length saved))=saved)by(pose proof(references [] saved [])as A;cbn [List.app length] in A;now rewrite app_nil_r in A);now rewrite R. Qed.
Lemma output_edges p ks vals:wires(fill ks vals p)=flat_map wires(map(fun i=>grab i ks vals)(wires p)).
Proof. induction p;cbn [fill wires flat_map map];rewrite ?IHp,?IHp1,?IHp2,?IHp3,?map_app,?flat_map_app,?app_nil_r;reflexivity. Qed.
Lemma gathers keys vals:NoDup keys->length keys=length vals->map(fun i=>grab i keys vals)keys=vals.
Proof. intros N L;destruct(NetProbeRollback.environment keys N vals(eq_sym L))as [env <-];apply map_ext_in;intros i I;apply grab_map,I. Qed.
Theorem linear_output p:linear p->Permutation(wires(image p))(seq 0(length(wires(fst p)))).
Proof. intro R;destruct R as [P N];unfold image;rewrite output_edges;set(keys:=wires(fst p))in *;set(vals:=rev(links 0(length keys)));
 eapply Permutation_trans with(l':=flat_map wires(map(fun i=>grab i keys vals)keys));[apply Permutation_flat_map,Permutation_map,Permutation_sym,P|].
 rewrite gathers;[|exact N|unfold vals,links;rewrite length_rev,length_map,length_seq;reflexivity];unfold vals;eapply Permutation_trans;[apply Permutation_flat_map,Permutation_sym,Permutation_rev|rewrite link_edges;reflexivity]. Qed.
(** The finite stock fixes the literal nodes of the output rule once.
    Plugging its ports leaves the size of each captured subtree unrestricted. *)
Definition size_bound stock:=fold_right Nat.max 1(map(fun p=>agents(image p))stock).
Lemma bounded stock p:In p stock->agents(image p)<=size_bound stock.
Proof. induction stock as [|q qs IH];[contradiction|];intros [<-|I];unfold size_bound;cbn [map fold_right];[apply Nat.le_max_l|eapply Nat.le_trans;[apply IH,I|apply Nat.le_max_r]]. Qed.
