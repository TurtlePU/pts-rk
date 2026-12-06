(** Recover the identical seven-field typing row at fixed receiver widths.
    All guard services run within EA. Neither donor width occurs in the fee. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptCompactPrice Require Budget.
From ManuscriptCompactRaw Require Guard.
From ManuscriptCompactTyping Require Walk Guards.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma original_rows:Walk.originals.
Proof.
 intros G p B k a M member fit head kids old.
 destruct M as [R H P L ru rx].
 pose(fee:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 188 400 ltac:(lia) G B)ru).
 exact(Guard.originals G(p 0)(p 1)(p 3)(p 2)(p 5)(p 6)B k a member R H P fee fit kids old).
Qed.
Definition width z:=it 512 z.
Lemma fits G z:derives G(Le(Walk.room z)(width z)).
Proof.
 eapply transitive;[apply (ArithmeticTermTowerBounds.monotone 400),Budget.fixed_height|].
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Theorem copy G V H W R U P X L z n D E c s T g
 (oldraw:derives G(model W R(Succ W)))(oldsix:derives G(TypingProgram.model V R(Succ W)H))
 (newraw:derives G(model U P(Succ U)))(newsix:derives G(TypingProgram.model X P(Succ U)L))
 (ur:derives G(Le(width z)U))(xr:derives G(Le(width z)X))
 (nf:derives G(Le n z))(df:derives G(Le D z))(ef:derives G(Le E z))(cf:derives G(Le c z))
 (sf:derives G(Le s z))(tf:derives G(Le T z))(gf:derives G(Le g z))
 (old:derives G(typed V H n D E c s T g)):derives G(typed X L n D E c s T g).
Proof.
 pose(p:=fun i=>nth i[V;H;R;W;z;U;P;X;L]Zero).
 pose(x:=fun i=>nth i[c;n;D;E;s;T;g]Zero).
 assert(fit:Install.fit G z[n;D;E;c;s;T;g]).
 { repeat apply Conversion.cons_fit;first[assumption|apply Conversion.nil_fit]. }
 pose(space:=fits G z).
 exact(Walk.recover original_rows G p x oldsix(and_intro _ _ _ oldraw(and_intro _ _ _ newraw(and_intro _ _ _ newsix
  (and_intro _ _ _ (transitive _ _ _ _ space ur)(transitive _ _ _ _ space xr)))))old fit).
Qed.
Print Assumptions copy.
