import GovLean.CorporateQuestions

/-! # The answers to the ten corporate questions -/

namespace GovLean.Tests.CorporateQuestions
open GovLean.CorporateQuestions

example : answers vp = [.valid, .defective ["157b.board-first"], .deferToCounsel ["157a.charter"],
    .deferToCounsel ["157.enough-shares"]] := by decide
example : answers ceo = [.valid, .defective ["157c.no-self-grant"], .defective ["157c.limits-fixed"]] := by decide
example : answers silent = [.defective ["141f.consent"], .valid] := by decide
example : answers deadlock = [.defective ["141b.vote"], .defective ["141b.quorum"]] := by decide
example : answers alone = [.defective ["case.consent-quorum"], .valid, .valid] := by decide
example : answers advisor = [.defective ["153a.par"], .valid] := by decide
example : answers authorize = [.valid, .defective ["228e.notice"], .defective ["242b2.class-vote"],
    .defective ["242b1.order"]] := by decide
example : answers remove = [.valid, .defective ["141k.majority"], .defective ["141k.majority"],
    .defective ["141k.cause"]] := by decide
example : answers forgot = [.defective ["157b.board-first"], .valid, .defective ["204b1.contents"],
    .defective ["204c.submit"]] := by decide
example : answers sell = [.valid, .defective ["102b4.merger-vote"], .defective ["147.final-form"]] := by decide

end GovLean.Tests.CorporateQuestions
