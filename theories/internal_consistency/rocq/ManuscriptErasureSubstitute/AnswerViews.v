(** Transport a returned pair along its input equalities or into the smaller
    original donor used by all recursive calls. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCallArguments ArithmeticRawSubstitutionModelSyntax.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites Answer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Lemma sub_ren W R k u a b f:rename_formula f(sub W R k u a b)=sub(rn f W)(rn f R)(rn f k)(rn f u)(rn f a)(rn f b).
Proof. unfold sub,original;rewrite fact_rename;reflexivity. Qed.
Lemma scope_ren W R n a f:rename_formula f(scoped W R n a)=scoped(rn f W)(rn f R)(rn f n)(rn f a).
Proof. unfold scoped,original;rewrite fact_rename;reflexivity. Qed.
Lemma align G W R V H n m k w a a' t t'
 (depth:derives G(Eq n m))(body:derives G(Eq a a'))(subject:derives G(Eq t t'))
 (p:derives G(result W R V H n k w a t)):derives G(result W R V H m k w a' t').
Proof.
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ p);intros J f v mv r c;rewrite result_ren.
 eapply(Answer.put _ _ _ _ _ _ _ _ _ _ v).
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(mv _ body)|apply eq_reflexivity|exact r].
 - eapply ArithmeticCallArguments.three_equal;[exact(mv _ depth)|exact(mv _ subject)|apply eq_reflexivity|exact c].
Qed.

Definition trim G B S W R U P V H n k w a t
 (base:derives G(model B S(Succ B)))(dest:derives G(model W R(Succ W)))(work:derives G(model U P(Succ U)))
 (inc:derives G(Le W U))(room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))
 (arg:derives G(scoped B S n w))(body:derives G(scoped B S(Succ n)a))(cut:derives G(Le k n))
 (written:derives G(result U P V H n k w a t)):derives G(result W R V H n k w a t).
Proof.
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ written);intros J f v mv row code;rewrite result_ren.
 pose proof(mv _ base)as s;pose proof(mv _ dest)as d;pose proof(mv _ work)as p;rewrite model_rename in s,d,p.
 pose proof(mv _ room)as space;cbn[rename_formula]in space;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename in space.
 pose proof(mv _ arg)as sw;pose proof(mv _ body)as sa;rewrite scope_ren in sw,sa.
 exact(Answer.narrow J _ _ _ _ _ _ _ _ _ _ _ _ _ _ s d p (mv _ inc)space sw sa(mv _ cut)row code).
Qed.
Print Assumptions trim.
