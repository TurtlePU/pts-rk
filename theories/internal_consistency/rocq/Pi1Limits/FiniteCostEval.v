(** Direct numerical evaluation. The hull traversal carries the previous tower
    value, so each level computes a single new power. *)
From Stdlib Require Import Arith.PeanoNat PArith.PArith Bool.Bool Lists.List Lia.
From Hw Require Syntax BinaryCodec SyntaxCodec HSetoidSemantics.
From AppendixA Require FiniteCodes FiniteModel.
From ModelData Require Table.
From ModelTruth Require Assignment Table.
From FiniteReflection Require Reading Diagram.
From Pi1Limits Require FiniteCost.
Import ListNotations.
Module H:=Hw.Syntax.
Module F:=FiniteModel.
Module T:=ModelTruth.Table.
Module D:=ModelData.Table.
Module HS:=HSetoidSemantics.

Fixpoint scan height a : nat*nat :=
 match height with
 | 0=>(0,0)
 | S j=>let '(low,old):=scan j a in let high:=2^low in
   (high,if a <? low then old else Nat.pred high)
 end.
Lemma scanned h a : scan h a=(FiniteCodes.tower h,FiniteCodes.hull h a).
Proof.
 induction h;[reflexivity|]. cbn [scan];rewrite IHh;cbn [FiniteCodes.hull FiniteCodes.tower].
 destruct(a <? FiniteCodes.tower h);[reflexivity|]. rewrite Nat.ones_equiv;reflexivity.
Qed.
Fixpoint term k (env:nat->nat) t :=
 match t with
 | H.Var i=>env i
 | H.Fn1 0 a=>snd(scan (S k)(term k env a))
 | _=>0 end.
Lemma term_exact k t rho : term k (fun i=>F.val k(rho i)) t =
 F.val k(HS.hs_term_denote (F.model k) rho t).
Proof.
 induction t as [i|c|f a ih|g a ih b jh];try reflexivity.
 destruct f;[cbn [term];rewrite scanned,ih;reflexivity|reflexivity].
Qed.
Definition push (x:nat)(env:nat->nat) i:=match i with 0=>x|S j=>env j end.
Fixpoint eval k (env:nat->nat) p :=
 match p with
 | H.Eq a b=>term k env a =? term k env b
 | H.Rel2 0 a b=>Nat.testbit(term k env b)(term k env a)
 | H.Imp a b=> implb(eval k env a)(eval k env b)
 | H.Not a=>negb(eval k env a)
 | H.All a=>forallb(fun x=>eval k(push x env)a)(seq 0 (D.size k))
 | _=>false end.
Lemma term_ext k t e f (same:forall i,e i=f i):term k e t=term k f t.
Proof. induction t;try reflexivity;[apply same|destruct n;cbn [term];congruence]. Qed.
Lemma eval_ext k p : forall e f,(forall i,e i=f i)->eval k e p=eval k f p.
Proof.
 induction p;intros e f same;cbn [eval];try reflexivity.
 - now rewrite !(term_ext k _ e f same).
 - destruct n;[now rewrite !(term_ext k _ e f same)|reflexivity].
 - now rewrite (IHp1 _ _ same),(IHp2 _ _ same).
 - now rewrite (IHp _ _ same).
 - induction (seq 0 (D.size k)) as [|x xs rest];[reflexivity|]. cbn [forallb];rewrite rest. f_equal;apply IHp;intros [|i];[reflexivity|apply same].
Qed.
Lemma exact_eval k p : forall rho, eval k (fun i=>F.val k(rho i)) p=true <->
 HS.hs_formula_denote (F.model k) rho p.
Proof.
 induction p as [a b|f a|f a b|f a b c|a ih b jh|a ih|a ih];intro rho;
   cbn [eval HS.hs_formula_denote].
 - rewrite Nat.eqb_eq,!term_exact;split;[apply F.ext|intros ->;reflexivity].
 - intuition discriminate.
 - destruct f;[rewrite !term_exact;reflexivity|cbn;intuition discriminate].
 - intuition discriminate.
 - rewrite implb_true_iff,ih,jh;reflexivity.
 - rewrite negb_true_iff,<-Bool.not_true_iff_false;now rewrite ih.
 - rewrite forallb_forall. split.
   + intros all x;apply ih. specialize(all(F.val k x) ltac:(apply in_seq;pose proof(F.bound k x);unfold D.size;lia)).
     erewrite eval_ext;[exact all|intros [|j];reflexivity].
   + intros all i inside;apply in_seq in inside.
     assert(small:i<D.size k)by lia. specialize(all(F.box k i)).
     apply ih in all.
     erewrite eval_ext;[exact all|]. intros [|j];[symmetry;apply F.unbox,small|reflexivity].
Qed.

Definition at_word k p e := eval k (fun i=>F.val k(Assignment.get k e i)) p.
Theorem word_exact k p e : at_word k p e=true <-> T.den k e p.
Proof. apply exact_eval. Qed.

Print Assumptions scanned.
Print Assumptions exact_eval.
Print Assumptions word_exact.
