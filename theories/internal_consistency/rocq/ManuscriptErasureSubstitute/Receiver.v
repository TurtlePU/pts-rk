(** The original substitution paired with the output Code can be moved into
    that six-rule table's raw checker. The small bound still belongs to the
    original answer donor. This is the cutoff-zero classifier interface. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticDiscreteOrder ArithmeticModelCarrier ArithmeticOrderDeductions.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Answer RawWrites Frame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.

Definition at_cut G B T V H W R n k w a t' Z
 (base:derives G(model B T(Succ B)))(joint:derives G(model W R(Succ W)))(inc:derives G(Le B W))
 (answer:derives G(Answer.result B T V H n k w a t'))
 (use:forall J f y,moves G J f->derives J(Le y(rn f B))->
   derives J(sub(rn f W)(rn f R)(rn f k)(rn f w)(rn f a)y)->
   derives J(erases(rn f V)(rn f H)(rn f n)(rn f t')y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ answer);intros J f y mv original code.
 pose proof(mv _ base)as b;pose proof(mv _ joint)as d;rewrite model_rename in b,d.
 exact(use J f y mv(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3 original))
  (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv _ inc)b d original)code).
Qed.

Definition zero G e n w a t' Z
 (fund:derives G(Frame.frame e))(answer:derives G(Answer.result(e 10)(e 11)(e 12)(e 13)n Zero w a t'))
 (use:forall J f y,moves G J f->derives J(Le y(rn f(e 10)))->
   derives J(sub(rn f(e 20))(rn f(e 21))Zero(rn f w)(rn f a)y)->
   derives J(erases(rn f(e 12))(rn f(e 13))(rn f n)(rn f t')y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(le:=ArithmeticOrderDeductions.transitive _ _ _ _ (get _ _ answer_base fund)
   (ArithmeticOrderDeductions.transitive _ _ _ _ (get _ _ base_scope fund)
   (ArithmeticOrderDeductions.transitive _ _ _ _ (get _ _ scope_shift fund)(get _ _ shift_target fund)))).
 exact(at_cut G (e 10)(e 11)(e 12)(e 13)(e 20)(e 21)n Zero w a t' Z
   (get _ _ answer_raw fund)(get _ _ target_raw fund)le answer use).
Qed.
Print Assumptions zero.
