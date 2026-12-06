(** Write the syntax frame for a binder descent or for entering the single
    donor. Each operation writes one tape digit or starts one length-zero
    tape, independently of the size of its predecessor's proof tree. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutSpine CutCodomain CutRequests.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticMultiplicationOrder ArithmeticSuccessorDeductions ArithmeticTableAppend.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rr e op xs:=(fact(e 6)(Succ(e 5))op xs).
Definition fresh_tape e x:=ArithmeticTableAppend.append Zero(Succ(CutSpine.word e))Zero x.
Definition append e T i x:=ArithmeticTableAppend.append T(Succ(CutSpine.word e))(Succ i)x.
Theorem descend G (cut:bool)e T base i v
 (history:derives G(CutSpine.path cut e T base i(CutSpine.tip v)))
 (fit:forall j,j<12->derives G(Le(v j)(CutSpine.word e)))
 (registered:derives G(CutSpine.certified e(CutSpine.next v)))
 (old:derives G(Le(CutSpine.tip v)(CutSpine.word e)))(new:derives G(Le(CutSpine.next v)(CutSpine.word e)))
 (n:derives G(rr e Natural[v 0;v 5]))(sn:derives G(rr e Natural[v 7;Succ(v 5)]))
 (m:derives G(rr e Natural[v 2;v 6]))(sm:derives G(rr e Natural[v 8;Succ(v 6)]))
 (domain:derives G(CutSpine.act_term cut e i(v 4)(v 10)(v 11)))
 (operand:derives G(if cut then rr e Shift[Zero;v 4;v 9] else Eq(v 4)(v 9))):
 derives G(CutSpine.path cut e(append e T i(CutSpine.next v))base(Succ i)(CutSpine.next v)).
Proof. apply CutSpine.under_binder;try assumption;unfold CutSpine.link;cbn[ArithmeticClauseInvariant.formulas];
 repeat first[assumption|apply eq_reflexivity|apply and_intro]. Qed.
Lemma tape_room G cut e T base i x n B (path:derives G(CutSpine.path cut e T base i x))
 (index:derives G(Le i n))(fee:derives G(Le(tape_limit(CutSpine.word e)n)B)):derives G(Le T B).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(and_left _ _ _(and_left _ _ _ path))|].
 eapply transitive;[|exact fee];apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,
 ArithmeticSuccessorDeductions.successor_monotone,index. Qed.
Definition live e T m (a s:env):env:=fun i=>nth i
 [e 12;e 13;a 2;a 3;m;Zero;T;m;a 0;a 1;a 2;a 3;a 4;s 0;s 1;s 2;s 3;s 4;s 5]Zero.
Definition donor_base (e a:env)m:=CutSpine.state(e 12)(e 13)(a 2)(a 3)m.
Theorem borrow G e T m a s j y
 (w:=live e T m a s)(x:=donor_base e a m)
 (history:derives G(CutSpine.path true e T(CutSpine.cut_base e)m(CutSpine.tip a)))
 (crossed:derives G(Le m(e 1)))(word:derives G(Le x(CutSpine.word e)))
 (fit:forall i,i<19->derives G(Le(w i)(e 0)))
 (action:derives G(CutFrames.syntax false e w j y)):
 derives G(CutRequests.match_frame(CutCodomain.relation CutFrames.opened)false e(fresh_tape e x)j y(cj(a 2)(a 3))).
Proof.
 apply(CutFrames.request _ false _ w _ _ _ _ fit);[|exact action].
 exact(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ crossed(and_intro _ _ _ history(CutSpine.begin_path _ false _ _ word)))).
Qed.
Print Assumptions descend.
Print Assumptions borrow.
