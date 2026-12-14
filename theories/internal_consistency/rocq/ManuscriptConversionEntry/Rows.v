(** Rows on the old signed certificate, both full classifier cuts and their
    exact erased outputs. All erasures of terms use the receiving six table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptSignedSubstitution Require Frame Operand.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptDeletionConversion Require Case CutCodes Renew.
From ManuscriptConversionEntry Require View.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition base(p a w:env) C z:=
 And(Frame.setup(Case.machine p))
 (And(Operand.active(Case.machine p)(w 1)(w 2)z)
 (And(fact(p 1)(Succ(p 0))Tree[Succ(w 1);a 6;a 9;a 10])
 (And(erases(p 14)(p 15)(w 1)(w 5)z)
 (And(erases(p 14)(p 15)(Succ(w 1))(a 3)(a 9))
 (And(erases(p 14)(p 15)(Succ(w 1))(a 4)(a 10))
 (And(Invariant.cut p w(w 5)(a 3)C)
 (And(Invariant.cut p w(w 5)(a 4)(w 13))(Le C(p 20))))))))).
Definition data(p a w:env) C z x y:=
 And(base p a w C z)
 (And(CutCodes.wires(Case.machine p)(w 1)(w 2)z C(a 9)x)
     (CutCodes.wires(Case.machine p)(w 1)(w 2)z(w 13)(a 10)y)).
Lemma base_ren p a w C z f:rename_formula f(base p a w C z)=base(act f p)(act f a)(act f w)(rn f C)(rn f z).
Proof. unfold base,Invariant.cut,LookupBanks.rows;cbn[rename_formula];
 rewrite Frame.setup_ren,Operand.active_ren,!fact_rename,!erases_ren;reflexivity. Qed.
Lemma data_ren p a w C z x y f:rename_formula f(data p a w C z x y)=
 data(act f p)(act f a)(act f w)(rn f C)(rn f z)(rn f x)(rn f y).
Proof. unfold data;cbn[rename_formula];rewrite base_ren,!Renew.wires_ren;reflexivity. Qed.
Lemma compose p a w C z x y f g:data(act g(act f p))(act g(act f a))(act g(act f w))C z x y=
 data(act(fun i=>g(f i))p)(act(fun i=>g(f i))a)(act(fun i=>g(f i))w)C z x y.
Proof. unfold data,base;rewrite View.machine_comp;unfold Invariant.cut,LookupBanks.rows,Invariant.bank,mapped;
 cbn [Nat.add];repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity. Qed.
