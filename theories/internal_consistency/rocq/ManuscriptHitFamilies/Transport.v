(** Dependent family comparison at two actual full substitutions. Every
    temporary model is allocated in EA. The caller chooses the final raw
    and six tables; all three returned numbers have the same fixed bound. *)
From ManuscriptHitFamilies Require Export Rows Cuts Edges Bank.
From ManuscriptHitFamilies Require Receive.
From ManuscriptUntaggedEquality Require StageAllocation StageModels.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews ErasureFunction TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptErasureSubstitute Require Import RawWrites.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation md W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).

Section Transfer.
Variables (G:list formula)(z V H W R U P X K:term).
Context (v:derives G(Le V z))(w:derives G(Le W z))(old:derives G(md W R))(source:derives G(six V H W R))
 (dst:derives G(md U P))(joint:derives G(six X K U P))(raw_room:derives G(Le(Bank.raw_width z)U))
 (six_room:derives G(Le(Bank.width z)X)).

Theorem from_edges n u B T w' b v0 D Y w0 d
 (left:derives G(Cuts.side V H W R n u B T w' b))(right:derives G(Cuts.side V H W R n v0 D Y w0 d))
 (body:Edges.edge G V H(Succ n)b d)(arg:Edges.edge G V H n w' w0):
 derives G(Rows.result(Bank.width z)X K n T Y).
Proof.
 eapply(StageAllocation.open_at G z 2560 4 Bank.levels);intros J f m Q L tables.
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite Cuts.side_ren in l,r.
 pose proof(m _ old)as o;pose proof(m _ source)as j;rewrite model_rename in o;rewrite model_ren in j.
 pose proof(m _ dst)as dest;pose proof(m _ joint)as sx;rewrite model_rename in dest;rewrite model_ren in sx.
 pose proof(m _ raw_room)as ru;pose proof(m _ six_room)as rx.
 cbn [rename_formula] in ru,rx;unfold Bank.raw_width in ru;unfold Bank.width in rx;
 rewrite ArithmeticTermTowerBounds.iterate_rename in ru,rx.
 pose(found:=Bank.compare J (rn f z)(rn f V)(rn f H)(rn f W)(rn f R)Q L
  (m _ v)(m _ w)o j tables _ _ _ _ _ _ _ _ _ _ _ l r
  (Edges.move _ _ _ _ _ _ _ _ m body)(Edges.move _ _ _ _ _ _ _ _ m arg)).
 rewrite Rows.result_ren;unfold Bank.width;rewrite ArithmeticTermTowerBounds.iterate_rename.
 exact(Receive.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (StageModels.raw_model _ _ _ _ _ _ tables)
  (snd(StageModels.members _ _ _ _ _ _ tables 3 ltac:(lia))) dest sx ru rx found).
Qed.

Theorem at_receiver n u B T w' b v0 D Y w0 d e f
 (lc:derives G(sub W R Zero u B T))(rc:derives G(sub W R Zero v0 D Y))
 (lb:derives G(erases V H(Succ n)B b))(rb:derives G(erases V H(Succ n)D d))
 (bodies:derives G(SignedRows.row V H(Succ n)e b d))
 (lo:derives G(erases V H n u w'))(ro:derives G(erases V H n v0 w0))
 (operands:derives G(SignedRows.row V H n f w' w0)):
 derives G(Rows.result(Bank.width z)X K n T Y).
Proof.
 exact(from_edges _ _ _ _ _ _ _ _ _ _ _ (and_intro _ _ _ lo(and_intro _ _ _ lb lc))
  (and_intro _ _ _ ro(and_intro _ _ _ rb rc))(Edges.written _ _ _ _ _ _ e bodies)(Edges.written _ _ _ _ _ _ f operands)).
Qed.

Theorem same_operand n u B T b D Y d w' e
 (lc:derives G(sub W R Zero u B T))(rc:derives G(sub W R Zero u D Y))
 (lb:derives G(erases V H(Succ n)B b))(rb:derives G(erases V H(Succ n)D d))
 (body:derives G(SignedRows.row V H(Succ n)e b d))(op:derives G(erases V H n u w')):
 derives G(Rows.result(Bank.width z)X K n T Y).
Proof.
 exact(from_edges _ _ _ _ _ _ _ _ _ _ _ (and_intro _ _ _ op(and_intro _ _ _ lb lc))
  (and_intro _ _ _ op(and_intro _ _ _ rb rc))(Edges.written _ _ _ _ _ _ e body)
  (Edges.equal _ _ _ _ _ _(eq_reflexivity _ _))).
Qed.

Theorem equal_operand n u v0 B T b D Y d w' w0 e
 (eqn:derives G(Eq u v0))(lc:derives G(sub W R Zero u B T))(rc:derives G(sub W R Zero v0 D Y))
 (lb:derives G(erases V H(Succ n)B b))(rb:derives G(erases V H(Succ n)D d))
 (body:derives G(SignedRows.row V H(Succ n)e b d))(lo:derives G(erases V H n u w'))(ro:derives G(erases V H n v0 w0)):
 derives G(Rows.result(Bank.width z)X K n T Y).
Proof.
 pose(lo':=transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eqn lo).
 pose(same:=ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ source old lo' ro).
 exact(from_edges _ _ _ _ _ _ _ _ _ _ _ (and_intro _ _ _ lo(and_intro _ _ _ lb lc))
  (and_intro _ _ _ ro(and_intro _ _ _ rb rc))(Edges.written _ _ _ _ _ _ e body)(Edges.equal _ _ _ _ _ _ same)).
Qed.
End Transfer.
Print Assumptions at_receiver.
Print Assumptions same_operand.
Print Assumptions equal_operand.
