(** Allocate all four six tables and their common original model. The cut
    constructors select the two endpoint erasures in the final six table. *)
From ManuscriptPricedJoin Require Family Assembly Result.
From ManuscriptHitFamilies Require Bank Cuts.
From ManuscriptUntaggedEquality Require StageAllocation StageModels.
From ManuscriptFixedSubstitute Require Prices.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptPassCertificateCost Require Double.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma in_bank G z V H W R P K n u B T w b v D Y o t e f h
 (vw:le G V z)(ww:le G W z)(hz:le G(Family.price h)z)
 (old:derives G(raw W R))(joint:derives G(six V H W R))(bank:Bank.tables G z P K)
 (left:derives G(Cuts.side V H W R n u B T w b))(right:derives G(Cuts.side V H W R n v D Y o t))
 (body:derives G(SignedRows.row V H(Succ n)e b t))(arg:derives G(SignedRows.row V H n f w o))
 (bb:le G b(Q h))(bw:le G w(Q h))(bt:le G t(Q h))(bo:le G o(Q h))(be:le G e(Q h))(bf:le G f(Q h)):
 derives G(Result.packet(Bank.width z)(K 3)(Family.price h)n T Y).
Proof.
 pose(orig:=StageModels.raw_model _ _ _ _ _ _ bank);pose(dst:=snd(StageModels.members _ _ _ _ _ _ bank 3 ltac:(lia))).
 pose(cut:=Cuts.into G z V H W R (Bank.raw_width z)P(Bank.width z)(K 3)).
 assert(cr:le G(it Prices.raw z)(Bank.raw_width z))by(apply ArithmeticTermTowerBounds.height_monotone;unfold Prices.raw;lia).
 assert(cs:le G(it Prices.six z)(Bank.width z))by(apply ArithmeticTermTowerBounds.height_monotone;unfold Prices.six;lia).
 eapply(Cuts.read_pair G (Bank.raw_width z)P(Bank.width z)(K 3)n w b T o t Y _
  (cut _ _ _ _ _ _ vw ww old joint orig dst cr cs left)
  (cut _ _ _ _ _ _ vw ww old joint orig dst cr cs right)).
 intros J g m x y lc rc cx cy;rewrite Result.packet_ren.
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite Cuts.side_ren in l,r.
 pose proof(m _ old)as O;pose proof(m _ joint)as S;rewrite model_rename in O;rewrite model_ren in S.
 pose proof(m _ body)as bd;pose proof(m _ arg)as ar;unfold SignedRows.row in bd,ar;rewrite fact_rename in bd,ar.
 unfold Bank.raw_width in lc,rc;rewrite ArithmeticTermTowerBounds.iterate_rename in lc,rc.
 unfold Bank.width in cx,cy|-*;rewrite ArithmeticTermTowerBounds.iterate_rename in cx,cy|-*.
 apply(Result.put _ _ _ _ _ _ _ _ _ cx cy).
 exact(Assembly.compare J (rn g z)(rn g V)(rn g H)(rn g W)(rn g R)(rn g P)(RoundLogic.mapped(rn g)K)
  (rn g n)(rn g u)(rn g B)(rn g T)(rn g w)(rn g b)(rn g v)(rn g D)(rn g Y)(rn g o)(rn g t)
  x y(rn g e)(rn g f)(rn g h)(m _ vw)(m _ ww)(m _ hz) O S (Bank.move _ _ _ _ _ _ m bank)
  l r bd ar lc rc (m _ bb)(m _ bw)(m _ bt)(m _ bo)(m _ be)(m _ bf)).
Qed.

Definition seed V W h := Add(Add V W)(Family.price h).
Theorem construct G V H W R n u B T w b v D Y o t e f h Z
 (old:derives G(raw W R))(joint:derives G(six V H W R))
 (left:derives G(Cuts.side V H W R n u B T w b))(right:derives G(Cuts.side V H W R n v D Y o t))
 (body:derives G(SignedRows.row V H(Succ n)e b t))(arg:derives G(SignedRows.row V H n f w o))
 (bb:le G b(Q h))(bw:le G w(Q h))(bt:le G t(Q h))(bo:le G o(Q h))(be:le G e(Q h))(bf:le G f(Q h))
 (use:forall J g,moves G J g->forall U P X K x y p,
 derives J(raw U P)->derives J(six X K U P)->le J p(Family.price(rn g h))->
 derives J(erases X K(rn g n)(rn g T)x)->derives J(erases X K(rn g n)(rn g Y)y)->
 derives J(SignedRows.row X K(rn g n)p x y)->derives J(rename_formula g Z)): derives G Z.
Proof.
 pose(z:=seed V W h).
 pose(prefix:=ArithmeticAdditionCancellation.extend_right G(Add V W)(Family.price h)).
 pose(vw:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G V W)prefix).
 pose(ww:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G V W)prefix).
 pose(hz:=ArithmeticDigitBounds.extend_left G(Add V W)(Family.price h)).
 eapply(StageAllocation.open_at G z 2560 4 Bank.levels);intros J g m P K bank.
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite Cuts.side_ren in l,r.
 pose proof(m _ old)as O;pose proof(m _ joint)as S;rewrite model_rename in O;rewrite model_ren in S.
 pose proof(m _ body)as bd;pose proof(m _ arg)as ar;unfold SignedRows.row in bd,ar;rewrite fact_rename in bd,ar.
 pose(found:=in_bank J (rn g z)(rn g V)(rn g H)(rn g W)(rn g R)P K(rn g n)
  (rn g u)(rn g B)(rn g T)(rn g w)(rn g b)(rn g v)(rn g D)(rn g Y)(rn g o)(rn g t)
  (rn g e)(rn g f)(rn g h)(m _ vw)(m _ ww)(m _ hz) O S bank l r bd ar
  (m _ bb)(m _ bw)(m _ bt)(m _ bo)(m _ be)(m _ bf)).
 assert(orig:derives J(raw(Bank.raw_width(rn g z))P)) by exact(StageModels.raw_model _ _ _ _ _ _ bank).
 assert(dst:derives J(six(Bank.width(rn g z))(K 3)(Bank.raw_width(rn g z))P))
  by exact(snd(StageModels.members _ _ _ _ _ _ bank 3 ltac:(lia))).
 eapply Result.take;[exact found|];intros I j mv x y p fee cx cy signed.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mv _ orig)as U;pose proof(mv _ dst)as X;rewrite model_rename in U;rewrite model_ren in X.
 rewrite Family.price_ren,ArithmeticEquality.rename_term_comp in fee.
 repeat rewrite (ArithmeticEquality.rename_term_comp n j g) in cx,cy,signed.
 rewrite (ArithmeticEquality.rename_term_comp T j g) in cx.
 rewrite (ArithmeticEquality.rename_term_comp Y j g) in cy.
 exact(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) _ _ _ _ x y p U X fee cx cy signed).
Qed.
Print Assumptions construct.
