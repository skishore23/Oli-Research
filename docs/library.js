const search = document.querySelector('form[role=search]');
if (search) {
  const input = search.querySelector('input');
  const subject = search.querySelector('select');
  const count = document.querySelector('.tally');
  const normalize = text => text.normalize('NFD').replace(/\p{M}/gu, '').toLowerCase();
  const rows = Array.from(document.querySelectorAll('[data-topic]'), item => ({
    item, text: normalize(item.innerText + ' ' + item.dataset.terms)
  }));
  function filter() {
    const words = normalize(input.value).trim().split(/\s+/);
    let visible = 0;
    for (const {item, text} of rows) {
      item.hidden = (subject.value && item.dataset.topic !== subject.value)
        || !words.every(word => text.includes(word));
      if (!item.hidden) visible++;
    }
    count.textContent = visible ? visible + (visible === 1 ? ' result' : ' results')
      : 'No results. Try a shorter search or all subjects.';
  }
  search.hidden = false;
  search.addEventListener('submit', event => event.preventDefault());
  search.addEventListener('input', filter);
  window.addEventListener('pageshow', filter);
  filter();
}

for (const button of document.querySelectorAll('.block button')) {
  const code = button.nextElementSibling.querySelector('code');
  button.hidden = false;
  button.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(code.textContent);
      button.textContent = 'Copied';
    } catch {
      const range = document.createRange();
      range.selectNodeContents(code);
      window.getSelection().removeAllRanges();
      window.getSelection().addRange(range);
      button.textContent = 'Selected for manual copy';
    }
    setTimeout(() => { button.textContent = 'Copy'; }, 2500);
  });
}
