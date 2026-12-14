(** Map the original elimination registers and the processed children to the
    converted-hit case. Both paired judgments retain their actual keys. *)
From Stdlib Require Import List Lia.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptCompactHit Require Joint Children Shared.
From ManuscriptCompactEntry Require Endpoint.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptConvertedHit Require Case.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitSite Require Physical.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).

Definition frame B P T M (a:env) := fields[B;T;B;P;B;M;a 0;a 1;a 2;a 13](fun _=>Zero).
Definition registers B PH k (a:env) F L U N x y ofn oarg :=
 fields[k;ofn;oarg;F;L;U;N;x;y;a 3;a 4;a 5;a 6;a 11;a 12;a 14;a 8;B;PH;a 7](fun _=>Zero).
Definition child (p:env) n D E c s h A g:=Endpoint.input(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)n D E c s h A g.
Lemma child_ren p n D E c s h A g f : rename_formula f(child p n D E c s h A g)=
 child(act f p)(rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f h)(rn f A)(rn f g).
Proof. apply Endpoint.input_ren. Qed.

Theorem at_models G e a h v F L U N x y cf cu c B P T M PH fn arg ofn oarg
 (base:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (site:HitTyping.site G e a h v F L U N x y cf cu c)
 (op:derives G(child fn(a 0)(a 1)(a 2)ofn F L(HitTyping.product a)(a 13)))
 (val:derives G(child arg(a 0)(a 1)(a 2)oarg U N(a 5)(a 11)))
 (fkey:derives G(Le ofn(Children.key_bound(e 20))))(ukey:derives G(Le oarg(Children.key_bound(e 20))))
 (room:derives G(Le(Children.width(e 20))B))(tab:Shared.tables G B P T M PH)
 (path:derives G(Edge.path B T(a 0)(a 8)U)):
 Case.site G(frame B P T M a)(registers B PH(Succ(e 4))a F L U N x y ofn oarg).
Proof.
 destruct tab as [[[raw six]labels]pass].
 pose(input:=Joint.at_models G e a h v F L U N x y cf cu c B P T M PH
  (fn 0)(fn 1)(fn 2)(fn 3)(fn 4)(fn 5)(arg 0)(arg 1)(arg 2)(arg 3)(arg 4)(arg 5)ofn oarg
  base fund site op val fkey ukey room raw six labels pass).
 pose(rest:=and_right _ _ _ input);pose(more:=and_right _ _ _ rest);pose(pairs:=and_right _ _ _ more).
 constructor.
 - exact(Models.Build_models _ _ _ _ _ _ _ raw six labels).
 - exact pass.
 - exact(and_left _ _ _ input).
 - exact(and_left _ _ _ pairs).
 - exact(and_right _ _ _ pairs).
 - exact(and_left _ _ _ rest).
 - exact(and_left _ _ _ more).
 - exact(Physical.old_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base fund site raw room).
 - exact path.
Qed.
Print Assumptions at_models.
