From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Hw Require Syntax Theories.
From TableHierarchy Require Import Check Language.
From HSepAdapter Require Rename.
Module H := Hw.Syntax.
Fixpoint term m i := match m with 0=>H.Var i|S n=>Theories.vh(term n i) end.
Lemma classified a (ok:Theories.term_wf Theories.TH a=true) :
 exists m i,a=term m i.
Proof.
 induction a as [i|c|g t ih|g s is t it];try discriminate.
 - exists 0,i;reflexivity.
 - destruct g as [|g];[|discriminate]. destruct (ih ok) as [m [i ->]].
   exists(S m),i;reflexivity.
Qed.
Fixpoint path m j i (k:nat->nat->query) := match m with
 | 0=>k j i
 | S n=>some_ j (both(vh i j)(path n (S j) j k)) end.
Lemma snoc m : forall j i k, path m j i(fun n x=>some_ n(both(vh x n)(k(S n)n)))=
 path(S m)j i k.
Proof. induction m;intros;cbn [path];[reflexivity|now rewrite IHm]. Qed.
Lemma read m i : forall f env k,read_term(term m i)f env k=path m f(env i)k.
Proof. induction m;intros;[reflexivity|cbn [term Theories.vh read_term];now rewrite IHm,snoc]. Qed.
Lemma member m i f env : Rename.base(term m i)f env=
 path m (S(S f))(env i)(fun _ z=>mem(S f)z).
Proof. apply read. Qed.
Print Assumptions classified.
Print Assumptions member.
