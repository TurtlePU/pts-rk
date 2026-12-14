(** Mutual signed-step induction and erasure induction. The physical key is
    field one in both walks, so all recursive calls use the same receiver. *)
From Stdlib Require Import List Lia.
From ManuscriptProbeDepth Require Export DepthCalls.
From ManuscriptObservationCost Require Views.
From ManuscriptArithmeticTyping Require TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Lemma aligned G xs ys (F:ArithmeticFactTransport.fields G xs ys):
 ArithmeticFactTransport.fields G(more xs)(more ys).
Proof. destruct xs,ys;try exact F;exact (successor _ _ _ (fst F),snd F). Qed.
Lemma membership code b i n d u v (I:In i(groups(selection code b))):
 code_node i=code /\ length(snd(output i Var))=length(fields code n d u v).
Proof. destruct code,b;cbn [selection groups In map] in I;repeat destruct I as [<-|I];try contradiction;
 split;reflexivity. Qed.
Lemma step G code b e d (M:derives G(subst_formula e(setup Var)))(I:derives G(history code e d)):
 derives G(instance 3(schema code)b e d Var).
Proof.
 rewrite setup_sub in M;rewrite matrix;unfold task;apply imp_intro.
 match goal with |-derives (?A::G) _=>pose proof(here G A) as Row;pose proof(under _ A _ M) as Model;pose proof(under _ A _ I) as Past end.
 eapply(DepthView.inspect _ (e 0)(e 3)(Succ(e 2))(e 1)(selection code b) _ _ ltac:(take Model) Row).
 intros i inc J f move B eqs kids ext guard.
 pose proof(move _ Row) as Old;rewrite fact_rename in Old|-*;cbn [rename_term] in Old|-*.
 pose proof(move _ Model) as S;rewrite setup_ren in S.
 pose proof(move _ Past) as P;unfold history in P;rewrite past_ren in P.
 set(xs:=fields code (Var 0) d (Var 1)(Var 2)).
 assert(L:length(snd(output i Var))=length(map(rename_term f)xs)).
 { rewrite length_map;apply(membership code b i _ _ _ _ inc). }
 assert(F:forall j,derives J(Eq(nth j(snd(output i Var))Zero)(nth j(map(rename_term f)xs)Zero))).
 { intro j;rewrite ArithmeticArgumentPruning.nth_rename;apply eqs. }
 pose proof(same_op _ _ inc) as op.
 assert (Canonical:derives J(fact((act f e)1)(Succ((act f e)0))(fst(output i Var))(snd(output i Var)))).
 { rewrite op;eapply ArithmeticFactTransport.transport;[apply Views.aligned;[symmetry;exact L|intro j;apply ArithmeticEquality.symmetry,F]|exact Old]. }
 assert (Key:derives J(Eq(nth 1(snd(output i Var))Zero)(rename_term f d))).
 { pose proof(eqs 1) as E;destruct code;exact E. }
 assert (K:derives J(EquationRows.rows((act f e)5)(Succ((act f e)4))(DepthView.kids i(raised Var)))).
 { eapply children;[rewrite (proj1(membership code b i (Var 0)d(Var 1)(Var 2) inc));exact P|exact Key|exact kids]. }
 pose proof(replay _ _ i Var S B Canonical K ext guard) as Out.
 rewrite new_output in Out;cbn [fst snd] in Out;rewrite op in Out.
 pose proof(ArithmeticFactTransport.transport _ _ _ _ _ _ (aligned _ _ _ (Views.aligned _ _ _ L F)) Out) as Result.
 destruct code;exact Result.
Qed.
Theorem run G code b e n d u v (M:derives G(setup e))
 (R:derives G(fact(e 1)(Succ(e 0))(opcode_of(selection code b))(fields code n d u v))):
 derives G(fact(e 5)(Succ(e 4))(opcode_of(selection code b))(fields code(Succ n)d u v)).
Proof.
 pose proof(BoundedWalk.all 3(schema code)(setup Var)(small code)(fun G e d b=>step G code b e d) G e
   ltac:(rewrite setup_sub;exact M)) as Every.
 pose proof(all_elim _ _ d Every) as Entry;rewrite prop_inst in Entry.
 exact(unpack _ _ _ _ _ _ _ _ Entry R).
Qed.
Print Assumptions run.
