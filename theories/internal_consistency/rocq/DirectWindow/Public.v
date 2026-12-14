(** Execute the ground specialization on plain data. Checking a proposed
    window uses neither a deduction of its root nor a proof that its entries
    are legal EA rules. Authenticity is needed to guarantee that search
    eventually finds an accepted window. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Matrix Ladder Observer Sequent Ports
 Proposition Sheet GroundTerms Fold Specialize Use Query.
Import DirectRKernel.Core DirectRCommonCodes.CommonCodes ListNotations.
Definition same_term (x y:E.term) : {x=y}+{x<>y}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition same_formula (x y:E.formula) : {x=y}+{x<>y}.
Proof. decide equality;apply same_term. Defined.
Definition result q names ws p w :=
 built ε(Arrow(Query.code q names ws)(Arrow(Fold.truth(Observation.accepts(Query.matrix q)p w))Bottom)).
Definition from_window q names ws p w L
 (root:sentence(label names 0)=negative(Query.matrix q)) (live:0<length names)
 (passed:verify(ledger names ws)(Query.matrix q)p w L=true) : result q names ws p w.
Proof.
 pose(bs:=Specialize.bits L names).
 assert(len:length bs=length names)by apply map_length.
 pose proof(bills _ _ _ (acquired _ _ _ _ _ passed))as paid.
 pose(a:=Observation.accepts(Query.matrix proof_query)p w).
 pose(b:=Observation.accepts(Query.matrix bottom_query)p w).
 assert(same:Query.bit q a b=Observation.accepts(Query.matrix q)p w)by(destruct q;reflexivity).
 assert(excl:Query.bit q a b=true -> bits_entry bs 0=false).
 { rewrite same;intro hit;unfold bs;rewrite refers,root;exact(rejects _ _ _ _ _ passed hit). }
 destruct(Query.specialize_bits q bs ws a b ltac:(lia) paid excl)as [z hz].
 exists z;rewrite same,len in hz;exact hz.
Defined.
Definition run q names ws p w (L:list nat) : option(result q names ws p w).
Proof.
 destruct(same_formula(sentence(label names 0))(negative(Query.matrix q)))as [root|bad];[|exact None].
 destruct(Nat.ltb_spec0 0 (length names))as [live|empty];[|exact None].
 destruct(Bool.bool_dec (verify(ledger names ws)(Query.matrix q)p w L)true)as [passed|failed];[|exact None].
 exact(Some(from_window q names ws p w L root live passed)).
Defined.
Lemma returns q names ws p w L (root:sentence(label names 0)=negative(Query.matrix q)) (live:0<length names)
 (passed:verify(ledger names ws)(Query.matrix q)p w L=true) :
 run q names ws p w L<>None.
Proof.
 (* Fix the premises before the decidable tests are unfolded. *)
 intros;unfold run;destruct(same_formula _ _)as [same|bad];[|contradiction].
 destruct(Nat.ltb_spec0 _ _)as [nonempty|empty];[|lia].
 destruct(Bool.bool_dec _ true);congruence.
Qed.
Print Assumptions run.
Print Assumptions returns.

Definition refuter_from q names ws p w (accepts:Observation.accepts(Query.matrix q)p w=true)
 (sample:result q names ws p w) : built ε(Arrow(Query.code q names ws)Bottom).
Proof.
 pose(C:=Query.code q names ws);pose(G:=ε & C).
 destruct sample as [z hz];rewrite accepts in hz.
 pose proof(Typing.weakening Ranks.RankSorts _ _ C hz)as use.
 unfold shift in use;rewrite !DirectRStructural.Structural.rename_arrow in use.
 pose proof(DirectRStructural.Structural.arrow_application _ _ _ _ _ use (tV G fzero))as partial.
 pose proof(Typing.weakening Ranks.RankSorts _ _ C DirectRFiniteTables.FiniteTables.top_inhabited)as trace.
 exists(lam C(app(app(shift z)V0)(shift top_proof))).
 apply(tLam (Query.formed _ _));eapply DirectRStructural.Structural.arrow_application;eassumption.
Defined.
Definition run_attack q names ws (p w:nat) (L:list nat) : option(built ε(Arrow(Query.code q names ws)Bottom)).
Proof.
 destruct(Bool.bool_dec (Observation.accepts(Query.matrix q)p w)true)as [hit|no];[|exact None].
 destruct(run q names ws p w L)as [sample|];[exact(Some(refuter_from _ _ _ _ _ hit sample))|exact None].
Defined.
Theorem attack_returns q names ws p w L (hit:Observation.accepts(Query.matrix q)p w=true)
 (sample:run q names ws p w L<>None) : run_attack q names ws p w L<>None.
Proof. unfold run_attack;destruct(Bool.bool_dec _ true);[destruct(run _ _ _ _ _ _)|];congruence. Qed.
Print Assumptions run_attack.
