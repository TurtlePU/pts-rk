(** One bounded code for the grade clock, both substitution histories, and
    the source call and its finite models at every stored return. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticGuardedReturnStream ArithmeticGuardedStreamReserve
 ArithmeticGuardedCapturedStream ArithmeticFusedContractedPriceOrigins ArithmeticHereditaryNormalSetup.
Module ArithmeticGuardedStreamCertificate.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticGuardedReturnStream.ArithmeticGuardedReturnStream ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation cap:=ArithmeticGuardedCapturedStream.cap.
Definition combined history (frame:nat->term):=tuple_term (map history ArithmeticGuardedStreamReserve.all_columns ++ map frame (seq 0 16)).
Local Lemma pair_height:ArithmeticTermTowerBounds.height (pair_term (Var 1) (Var 0))=36. Proof. reflexivity. Qed.
Definition pair_bound G a b w (pa:derives G (Le a w))(pb:derives G (Le b w)):derives G (Le (pair_term a b) (it 36 w)).
Proof.
 pose (pick:=fun i:nat=>match i with 0=>b|_=>a end).
 pose proof (ArithmeticTermTowerBounds.expression_bound (pair_term (Var 1)(Var 0)) G pick w ltac:(intros [|i];[exact pb|exact pa])) as p.
 rewrite pair_height,ArithmeticCallSyntax.pair_subst in p;exact p.
Defined.
Fixpoint bounded G w xs:Type:=match xs with []=>unit|t::ts=>(derives G (Le t w)*bounded G w ts)%type end.
Definition mapped G w A (f:A->term) (bound:forall a,derives G (Le (f a) w)):forall xs,bounded G w (map f xs).
Proof. induction xs as [|a t h];[exact tt|split;[exact (bound a)|exact h]]. Defined.
Definition join G w xs ys (left:bounded G w xs)(right:bounded G w ys):bounded G w (xs++ys).
Proof. induction xs as [|a t h];[exact right|split;[exact (fst left)|exact (h (snd left))]]. Defined.
Definition tuple_bound G xs w (entries:bounded G w xs):derives G (Le (tuple_term xs) (it (36*length xs) w)).
Proof.
 induction xs as [|a tail done];[apply zero|].
 replace (36*length (a::tail)) with (36+36*length tail) by (cbn [length];lia).
 rewrite ArithmeticTermTowerBounds.iterate_add;apply pair_bound.
 - eapply transitive;[exact (fst entries)|apply ArithmeticTermTowerBounds.increasing].
 - exact (done (snd entries)).
Defined.
Definition paid G v start pos k g j history frame (h:derives G (Le start (cap v)))
 (p:derives G (progress (Succ (cap v)) start pos k g j))
 (slots:forall c,derives G (room (history c) (width (Succ (cap v)) start) (Succ pos)))
 (locations:forall i,derives G (room (frame i) (width (Succ (cap v)) start) (Succ pos))):
 derives G (Le (combined history frame) (it 4511 v)).
Proof.
 pose (shelf:=fun t (r:derives G (room t (width (Succ(cap v)) start) (Succ pos)))=>
 transitive _ _ _ _ (ArithmeticGuardedStreamReserve.separate _ _ _ _ _ _ _ _ p r)
 (ArithmeticTermTowerBounds.monotone 11 G _ _ (ArithmeticGuardedStreamReserve.common _ _ _ h))).
 unfold combined;set (xs:=map history ArithmeticGuardedStreamReserve.all_columns ++ map frame (seq 0 16)).
 assert (size:length xs=23) by (unfold xs;rewrite length_app,!length_map,length_seq;reflexivity).
 change (it 4511 v) with (it (36*23+(11+3672)) v);rewrite ArithmeticTermTowerBounds.iterate_add.
 rewrite <-size;apply tuple_bound;rewrite ArithmeticTermTowerBounds.iterate_add;apply join;apply mapped;intro c;apply shelf;[apply slots|apply locations].
Defined.
Definition in_destination G P Q n D A U v t (pt:derives G (Le t (it 4511 v)))
 (pr:derives G (ArithmeticFusedContractedPriceOrigins.result 4511 P Q n D A U v)):
 derives G (And (Le t (syntax_bound Q))(Le t (normal_bound Q))).
Proof. apply and_intro;eapply transitive;[exact pt|exact (and_left _ _ _ (and_right _ _ _ pr))|exact pt|exact (and_right _ _ _ (and_right _ _ _ pr))]. Defined.
End ArithmeticGuardedStreamCertificate.
Print Assumptions ArithmeticGuardedStreamCertificate.paid.
Print Assumptions ArithmeticGuardedStreamCertificate.in_destination.
